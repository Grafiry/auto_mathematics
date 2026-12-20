"""Serial compilation of the arithmetic subproofs using prebuilt prerequisites."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,subprocess,os,sys
root=Path(__file__).resolve().parents[1]
os.chdir(root)
for k in ([int(a) for a in sys.argv[1:]] if sys.argv[1:] else range(19)):
    f=Path(f'Ptwo/EarlyBatch{k:02}.lean')
    start=datetime.now(timezone.utc)
    print(start.isoformat(), f,hashlib.sha256(f.read_bytes()).hexdigest(),flush=True)
    subprocess.run(['./run','--build',f,'-DwarningAsError=true'],check=True)
    end=datetime.now(timezone.utc)
    print(end.isoformat(),'PASS',f,'seconds',int((end-start).total_seconds()),flush=True)
print('All requested middle-price subproofs passed.',flush=True)
