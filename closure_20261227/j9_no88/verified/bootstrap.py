"""Unpack verified Linux wheels under this working directory only."""
import zipfile,hashlib,pathlib
from pathlib import Path
for line in Path("wheels/wheel_urls.txt").read_text().splitlines():
    url,sha = line.split()
    whl=Path("wheels") / url.rsplit("/",1)[-1]
    assert hashlib.sha256(whl.read_bytes()).hexdigest()==sha
    with zipfile.ZipFile(whl) as z:
        z.extractall("deps")
    print(whl,"verified")
import sys
sys.path.insert(1,'deps')
import flint, sympy,gmpy2
print(flint.__version__,sympy.__version__,gmpy2.version(),flint.ctx)
