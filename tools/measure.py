"""Read raster or OBJ/MTL files and emit measurements for the Lean checker."""
import json
import sys
from rig import inspect_rig
from subprocess import TimeoutExpired
from collections import Counter
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_UP
from pathlib import Path


def rgb(channels):
    return dict(zip(("red", "green", "blue"), channels, strict=True))


def image_facts(path):
    from PIL import Image
    with Image.open(path) as src:
        if getattr(src, "n_frames", 1) != 1:
            raise ValueError("expected a single frame")
        rgba = src.convert("RGBA")
    alpha = rgba.getchannel("A")
    counts = alpha.histogram()
    bbox = alpha.getbbox()
    ink = None
    if bbox:
        x, y, right, bottom = bbox
        ink = dict(x=x, y=y, width=right-x, height=bottom-y)
    pixels = (rgba.get_flattened_data() if hasattr(rgba, "get_flattened_data")
              else rgba.getdata())
    colors = Counter(p[:3] for p in pixels if p[3] == 255)
    color, n = colors.most_common(1)[0] if colors else (None, 0)
    return dict(width=rgba.width, height=rgba.height, visible=rgba.width*rgba.height-counts[0],
                opaqueCount=counts[255], ink=ink, dominant=rgb(color) if color else None,
                dominantCount=n)


def lines(path):
    with path.open(encoding="utf-8-sig") as src:
        for line in src:
            fields = line.partition("#")[0].split()
            if fields:
                yield fields[0], fields[1:]


def materials(path):
    result = {}
    name = None
    for key, args in lines(path):
        if key == "newmtl":
            name = " ".join(args)
            if not name or name in result:
                raise ValueError("missing or duplicate material name")
            result[name] = None
        elif key == "Kd":
            values = list(map(Decimal, args))
            if name is None or len(values) != 3 or not all(0 <= v <= 1 for v in values):
                raise ValueError("expected three Kd values in [0,1]")
            result[name] = rgb(int((v*255).to_integral_value(rounding=ROUND_HALF_UP)) for v in values)
    return result


def box(points):
    def edge(fn, rounding):
        return {axis: int((fn(col)*1000).to_integral_value(rounding=rounding))
                for axis, col in zip("xyz", zip(*points), strict=True)}
    return dict(lo=edge(min, ROUND_FLOOR), hi=edge(max, ROUND_CEILING))


def mesh_facts(path):
    vertices, sections, palette = [], [], {}
    name, material = "default", ""
    current = None
    for tag, args in lines(path):
        if tag == "mtllib":
            for filename in args:
                lib = (path.parent / filename).resolve()
                if not lib.is_relative_to(path.parent.resolve()) or lib.suffix.lower() != ".mtl":
                    raise ValueError("expected a local MTL file")
                entries = materials(lib)
                if palette.keys() & entries.keys():
                    raise ValueError("duplicate material definition")
                palette.update(entries)
        elif tag in ("o", "g", "usemtl"):
            if tag == "usemtl":
                material = " ".join(args)
            else:
                name = " ".join(args) or "default"
            current = None
        elif tag == "v":
            point = tuple(map(Decimal, args))
            if len(point) != 3 or not all(x.is_finite() for x in point):
                raise ValueError("expected finite XYZ vertex")
            vertices.append(point)
        elif tag == "f":
            if len(args) < 3:
                raise ValueError("face needs at least three vertices")
            if current is None:
                current = dict(name=name, material=material, indices=set(), triangles=0)
                sections.append(current)
            face = []
            for item in args:
                idx = int(item.split("/")[0])
                pos = idx-1 if idx > 0 else len(vertices)+idx
                if not 0 <= pos < len(vertices):
                    raise ValueError(f"invalid vertex index {idx}")
                face.append(pos)
            if len(set(face)) < 3:
                raise ValueError("face needs three distinct vertices")
            current["indices"].update(face)
            current["triangles"] += len(face)-2
    if not sections:
        raise ValueError("no mesh faces")
    for section in sections:
        mat = section["material"]
        if mat and mat not in palette:
            raise ValueError(f"undefined material {mat}")
        section["diffuse"] = palette.get(mat)
        section["bounds"] = box([vertices[i] for i in section.pop("indices")])
    return dict(vertices=len(vertices), parts=sections)


if __name__ == "__main__":
    try:
        path = Path(sys.argv[1])
        suffix = path.suffix.lower()
        reader = inspect_rig if suffix in {".glb",".fbx",".gltf"} else (
            mesh_facts if suffix == ".obj" else image_facts)
        print(json.dumps(reader(path)))
    except (OSError, ValueError, ArithmeticError, ImportError, IndexError, KeyError, TimeoutExpired) as exc:
        sys.exit(str(exc))
