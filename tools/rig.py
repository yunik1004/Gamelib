"""Normalize Assimp scenes into mesh, skeleton and keyframe measurements."""
import json
import math
import os
from pathlib import Path
import subprocess
import sysconfig
import tempfile


def assimp(*args):
    env = os.environ.copy()
    base = Path(__file__).resolve().parents[1] / ".lake/assimp/usr"
    local = base / "bin/assimp"
    binary = "assimp"
    if local.exists():
        binary = str(local)
        env["LD_LIBRARY_PATH"] = str(base/"lib"/sysconfig.get_config_var("MULTIARCH"))
    result = subprocess.run([binary, *args], capture_output=True, text=True,
                            errors="replace", timeout=60, env=env)
    if result.returncode:
        raise ValueError("Assimp import failed: " + (result.stdout + result.stderr)[-500:])


def animation_facts(anim, nodes):
    rate = anim.get("tickspersecond", 0)
    duration = anim["duration"]
    if rate <= 0 or duration < 0 or not math.isfinite(rate + duration):
        raise ValueError("invalid animation clock")
    tracks = []
    for channel in anim["channels"]:
        name = channel["name"]
        if name not in nodes:
            raise ValueError(f"unknown animation target {name}")
        for key, size in (("position",3), ("rotation",4), ("scaling",3)):
            frames = channel.get(key+"keys", [])
            if not frames:
                continue
            times = [t for t, _ in frames]
            if any(not 0 <= t <= duration+1e-5 for t in times) or any(
                    t >= u for t, u in zip(times,times[1:])):
                raise ValueError("invalid key times")
            if any(len(v) != size or not all(map(math.isfinite,v)) for _,v in frames):
                raise ValueError("invalid transform key")
            tracks.append(dict(node=name, kind=key, timesMs=[round(t*1000/rate) for t in times],
                               varying=any(v != frames[0][1] for _,v in frames)))
    return dict(name=anim.get("name",""), durationMs=round(duration*1000/rate), tracks=tracks)


def inspect_rig(path):
    with tempfile.TemporaryDirectory() as folder:
        out = Path(folder)/"model.json"
        assimp("export", path.resolve(), out, "-fassjson")
        scene = json.loads(out.read_text())
    meshes = scene["meshes"]
    joints = {b["name"] for m in meshes for b in m.get("bones", [])}
    animated = {c["name"] for a in scene.get("animations",[]) for c in a["channels"]}
    nodes, bones = set(), []

    def visit(node, parent):
        name = node.get("name", "")
        if name in nodes and name in joints | animated:
            raise ValueError(f"ambiguous animation or bone target {name}")
        nodes.add(name)
        if name in joints:
            bones.append(dict(name=name, parent=parent))
            parent = name
        for child in node.get("children", []):
            visit(child, parent)

    visit(scene["rootnode"], None)
    if joints - nodes:
        raise ValueError("unresolved bone target")
    vertices = triangles = bad = 0
    for mesh in meshes:
        n = len(mesh["vertices"]) // 3
        vertices += n
        for face in mesh["faces"]:
            if len(face) < 3 or any(not 0 <= i < n for i in face):
                raise ValueError("expected polygon mesh")
            triangles += len(face)-2
        if mesh.get("bones"):
            sums = [0.0]*n
            for bone in mesh["bones"]:
                for i,w in bone["weights"]:
                    if not 0 <= i < n or not 0 <= w <= 1:
                        raise ValueError("invalid bone weight")
                    sums[i] += w
            bad += sum(abs(x-1) > 0.001 for x in sums)
    clips = [animation_facts(anim,nodes) for anim in scene.get("animations",[])]
    return dict(vertices=vertices, triangles=triangles, bones=bones, clips=clips,
                invalidWeights=bad)
