import re,sys,os
H=os.path.expanduser('~')
ROOTS={'DirectedDistances':H+'/ext-src/dlqg1','DirectedUST':H+'/directed-distance-ust'}
imp=re.compile(r'^\s*((public|meta)\s+)*import(\s+all)?\s+([A-Za-z0-9_.]+)')
def path(m):
    r=m.split('.')[0]
    return os.path.join(ROOTS[r],m.replace('.','/')+'.lean') if r in ROOTS else None
cache={}
def imports(m):
    if m in cache: return cache[m]
    res=[];p=path(m)
    if p and os.path.exists(p):
        inc=False
        for line in open(p,encoding='utf-8'):
            if inc:
                if '-/' in line: inc=False
                continue
            if line.startswith('/-'):
                if '-/' not in line: inc=True
                continue
            mm=imp.match(line)
            if mm: res.append(mm.group(4))
            elif line.strip() and not line.startswith('--') and not line.startswith('module'):
                if not re.match(r'\s*(public |meta )*import',line): break
    cache[m]=res;return res
def clos(m0):
    seen=set();st=[m0];ext=set()
    while st:
        m=st.pop()
        if m in seen: continue
        p=path(m)
        if not p or not os.path.exists(p):
            ext.add(m);continue
        seen.add(m);st+=imports(m)
    return seen,ext
def n(s):
    t=0
    for m in s: t+=sum(1 for _ in open(path(m),encoding='utf-8'))
    return t
if __name__=='__main__':
    for m in sys.argv[1:]:
        s,e=clos(m)
        dd=[x for x in s if x.startswith('DirectedDistances')]; du=[x for x in s if x.startswith('DirectedUST')]
        print(f"{m}: mods={len(s)} lines={n(s)} (DD {len(dd)}/{n(dd)}, UST {len(du)}/{n(du)}) extern-direct-mods={len([x for x in e if x.startswith('Mathlib')])}")
