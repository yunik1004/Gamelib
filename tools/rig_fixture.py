"""Build an original two-joint test mesh with a one-second translation track."""
import base64
import json
from pathlib import Path
import struct
import sys


def generate(dest):
    dest.mkdir(parents=True, exist_ok=True)
    data = bytearray()
    views, accessors = [], []

    def add(kind, values, short=False, **kwargs):
        offset = len(data)
        flat = [x for row in values for x in row]
        data.extend(struct.pack("<" + ("H" if short else "f") * len(flat), *flat))
        views.append(dict(buffer=0, byteOffset=offset, byteLength=len(data)-offset))
        data.extend(bytes(-len(data) % 4))
        accessors.append(dict(bufferView=len(views)-1, componentType=5123 if short else 5126,
                              count=len(values), type=kind, **kwargs))
        return len(accessors)-1

    pos = add("VEC3", [(0,0,0),(1,0,0),(0,1,0),(1,1,0)], min=[0,0,0], max=[1,1,0])
    joints = add("VEC4", [(0,0,0,0)]*2+[(1,0,0,0)]*2, True)
    weights = add("VEC4", [(1,0,0,0)]*4)
    indices = add("SCALAR", [(i,) for i in (0,1,2,1,3,2)], True)
    matrices = add("MAT4", [[1,0,0,0,0,1,0,0,0,0,1,0,0,y,0,1] for y in (0,-1)])
    times = add("SCALAR", [(0,),(.5,),(1,)], min=[0], max=[1])
    motion = add("VEC3", [(0,1,0),(.25,1,0),(0,1,0)])
    primitive = dict(attributes=dict(POSITION=pos, JOINTS_0=joints, WEIGHTS_0=weights),
                     indices=indices, mode=4)
    model = dict(asset=dict(version="2.0"), scene=0, scenes=[dict(nodes=[0,3])],
                 nodes=[dict(name="Rig",children=[1]),dict(name="Base",children=[2]),
                        dict(name="Tip",translation=[0,1,0]),dict(name="Flag",mesh=0,skin=0)],
                 meshes=[dict(name="Cloth",primitives=[primitive])],
                 skins=[dict(joints=[1,2],skeleton=1,inverseBindMatrices=matrices)],
                 animations=[dict(name="Wave",samplers=[dict(input=times,output=motion)],
                                  channels=[dict(sampler=0,target=dict(node=2,path="translation"))])],
                 bufferViews=views, accessors=accessors, buffers=[dict(byteLength=len(data))])
    header = json.dumps(model).encode()
    header += b" " * (-len(header) % 4)
    body = struct.pack("<I4s",len(header),b"JSON")+header+struct.pack("<I4s",len(data),b"BIN\0")+data
    (dest/"flag.glb").write_bytes(struct.pack("<4sII",b"glTF",2,12+len(body))+body)
    model["buffers"][0]["uri"] = "data:application/octet-stream;base64,"+base64.b64encode(data).decode()
    (dest/"flag.gltf").write_text(json.dumps(model))


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
