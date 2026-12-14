"""Run real glTF, GLB and FBX round trips through the Lean inspector."""
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from rig import assimp, inspect_rig
from rig_fixture import generate


class RigTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name)
        generate(self.folder)

    def check(self, path, expected, marker):
        proc = subprocess.run(["lake","env","lean","--run","tools/Inspect.lean","flag",str(path)],
                              text=True, capture_output=True)
        text = proc.stdout+proc.stderr
        self.assertEqual(proc.returncode,expected,text)
        self.assertIn(marker,text)

    def test_formats(self):
        glb = self.folder/"flag.glb"
        files = [self.folder/"flag.gltf",glb]
        for fmt in ["fbx","fbxa"]:
            dest = self.folder/(fmt+".fbx")
            assimp("export",glb,dest,"-f"+fmt)
            files.append(dest)
        for path in files:
            with self.subTest(file=path.name):
                self.check(path,0,"PASS")
                scene = inspect_rig(path)
                self.assertEqual(scene["triangles"],2)
                self.assertEqual(scene["invalidWeights"],0)

    def test_wrong_joint(self):
        path = self.folder/"flag.gltf"
        model = json.loads(path.read_text())
        model["nodes"][2]["name"] = "Unexpected"
        path.write_text(json.dumps(model))
        self.check(path,1,"expected joint Tip")

    def test_missing_motion(self):
        path = self.folder/"flag.gltf"
        model = json.loads(path.read_text())
        del model["animations"]
        path.write_text(json.dumps(model))
        self.check(path,1,"expected clip Wave")

    def test_bad_container(self):
        path = self.folder/"flag.glb"
        path.write_bytes(b"bad")
        self.check(path,2,"ERROR")


if __name__ == "__main__":
    unittest.main()
