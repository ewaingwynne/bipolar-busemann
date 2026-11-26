import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import base_closure as b
PFX='DirectedDistances.'
for a in sys.argv[1:]:
    m=a if a.startswith(PFX) else PFX+a
    s=b.closure([m])
    out=[]
    for ns in ['KMSW','PlanarMap','PaperProofs','Probability','RandomWalk','DirectedPath','Paper','Recursive','Tauberian']:
        sub={x for x in s if x.startswith(PFX+ns+'.')}
        if sub: out.append(f'{ns} {len(sub)}m/{b.lines(sub)}l')
    print(f'{a}: total {len(s)}m/{b.lines(s)}l | '+'; '.join(out))
