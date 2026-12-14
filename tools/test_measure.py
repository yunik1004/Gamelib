"""Exercise file parsing and the Python-to-Lean boundary from the project root."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from measure import mesh_facts


class AssetTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.model = self.root / "sample.obj"
        (self.root / "sample.mtl").write_text("newmtl clay\nKd 1 0.5 0\n")
        self.header = ("mtllib sample.mtl\no tile\nusemtl clay\n"
                       "v -1.0001 0 0\nv 1 0 0\nv 1 1.0001 0\nv 0 1 0\n")

    def check_cli(self, profile, path, code):
        proc = subprocess.run(["lake", "env", "lean", "--run", "tools/Inspect.lean", profile, str(path)],
                              text=True, capture_output=True)
        self.assertEqual(proc.returncode, code, proc.stdout + proc.stderr)
        return proc.stdout + proc.stderr

    def test_negative_indices_groups_and_bounds(self):
        self.model.write_text(self.header + "f -4 -3 -2 -1\no tile\nf 1 2 3\n")
        facts = mesh_facts(self.model)
        a, b = facts["parts"]
        self.assertEqual(a["triangles"] + b["triangles"], 3)
        self.assertEqual(a["bounds"]["lo"]["x"], -1001)
        self.assertEqual(a["bounds"]["hi"]["y"], 1001)
        self.assertEqual(a["diffuse"], {"red": 255, "green": 128, "blue": 0})
        self.assertIn("PASS", self.check_cli("mesh", self.model, 0))
        self.assertIn("FAIL", self.check_cli("map02", self.model, 1))

    def test_malformed(self):
        self.model.write_text(self.header + "f 1 2 10\n")
        self.assertIn("invalid vertex index", self.check_cli("mesh", self.model, 2))
        image = self.root / "invalid.png"
        image.write_bytes(b"broken")
        self.assertIn("ERROR", self.check_cli("image", image, 2))

    def test_undefined_material(self):
        self.model.write_text(self.header + "usemtl absent\nf 1 2 3\n")
        with self.assertRaisesRegex(ValueError, "undefined material"):
            mesh_facts(self.model)

    def test_raster(self):
        path = self.root / "fixture.ppm"
        path.write_bytes(b"P6\n2 1\n255\n" + bytes([1, 2, 3])*2)
        self.assertIn("opaque=2", self.check_cli("image", path, 0))
        self.assertIn("expected 96x96", self.check_cli("gold", path, 1))


if __name__ == "__main__":
    unittest.main()
