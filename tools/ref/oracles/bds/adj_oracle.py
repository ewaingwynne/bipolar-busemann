import os, random, sys
sys.path.insert(0, 'tools/ref'); sys.path.insert(0, 'tools/ref/oracles'); sys.path.insert(0,'tools/ref/oracles/balldet')
import s171_oracle as S, walksim, kmsw, quadrant
from rigid_oracle import Sub, side_edges
from glue_oracle import lockstep
from collections import defaultdict

def faces_of(stage):
    phi = stage.phi; D = 2*len(stage.E); fid=[-1]*D; nf=0
    for d in range(D):
        if fid[d]<0:
            x=d
            while fid[x]<0: fid[x]=nf; x=phi[x]
            nf+=1
    oc = kmsw.outer_cycle(stage.UL, stage.UR, stage.LR, stage.LL)
    return fid, nf, fid[oc[0]]

def region(fid, outer, E, seeds, block):
    seeds=set(seeds); seeds.discard(outer); reg=set(seeds); st=list(seeds)
    cyc=defaultdict(list)
    for d,f in enumerate(fid): cyc[f].append(d)
    while st:
        f=st.pop()
        for d in cyc[f]:
            if (d>>1) in block: continue
            g=fid[d^1]
            if g==outer or g in reg: continue
            reg.add(g); st.append(g)
    return reg

def leftmost_path(Ws, start):
    # Ws: quadrant.Window of s; leftmost out edge by block rank (max)
    def rank(v,d):
        cyc=Ws.rot[v]; n=len(cyc)
        s=next((i for i in range(n) if cyc[i]%2==0 and cyc[(i-1)%n]%2==1),None)
        return None if s is None else (cyc.index(d)-s)%n
    out=defaultdict(list)
    for e,r in enumerate(Ws.E):
        if Ws.present(e): out[r[0]].append((e,r[1]))
    path=[]; v=start; seen=set()
    while out[v] and v not in seen:
        seen.add(v)
        c=[(rank(v,2*e),e,u) for e,u in out[v]]
        if any(x[0] is None for x in c): return path, False
        r,e,u=max(c); path.append(e); v=u
        if v in Ws.nonfinal: return path, True
    return path, True

def run(walks, seed, laws, K, N):
    rng=random.Random(seed); st=defaultdict(int); bad=[]
    for lawname in laws:
        law=walksim.Law(lawname)
        for _ in range(walks):
            steps=[law.sample(rng) for _ in range(N)]
            try: H=S.Half(steps,K)
            except AssertionError: continue
            ks=sorted(k for k in H.xs if -K<=k<=K)
            if len(ks)<3: continue
            lo,hi=min(ks),max(ks); src=set(H.xs[k] for k in range(lo,hi+1))
            cuts,_=H.cuts(src)
            if len(cuts)<8: continue
            wstar=cuts[len(cuts)//2]; sink=H.W.E[H.st.UL[-1]][1]
            oc=kmsw.outer_cycle(H.st.UL,H.st.UR,H.st.LR,H.st.LL)
            fullS=Sub(H,list(range(len(H.W.E))),oc[0])
            fidS,nfS,outS=faces_of(H.st)
            stages=kmsw.run_walk_stages(steps[:N//3],track=True)
            tau={}
            for k in range(lo,hi+1):
                for n,s_ in enumerate(stages):
                    if s_.E[s_.UL[-1]][0]==H.xs[k]: tau[k]=n;break
            for kind in ('ldp','sdp'):
                dd=fullS.dist_to(sink,kind)
                for left in (True,False):
                    for k in range(lo,hi+1):
                        if k not in tau: continue
                        P=fullS.geodesic(H.xs[k],sink,dd,left)
                        if P is None: continue
                        pre=[]
                        for f_ in P:
                            pre.append(f_)
                            if H.W.E[f_][1]==wstar: break
                        if any(H.W.E[f_][1] in H.frontier for f_ in pre[:-1]) or H.pos[H.W.E[P[-1]][1]]<H.pos[wstar]: continue
                        n=tau[k]; T=stages[n]
                        S_,s_,pi=lockstep(T,steps[n:N])
                        assert S_.E==H.W.E
                        Ps=set(P)
                        # sides of P in S, as face sets
                        Lf=region(fidS,outS,H.W.E,[fidS[2*e] for e in P],Ps)
                        Rf=region(fidS,outS,H.W.E,[fidS[2*e+1] for e in P],Ps)
                        fidT,nfT,outT=faces_of(T)
                        oldf=set(fidS[d] for d in range(2*len(T.E)) if fidT[d]!=outT)
                        # M^' faces in s
                        Ws=quadrant.Window(steps[n:N])
                        beta,ok=leftmost_path(Ws,0)
                        if not ok or not beta: st['skip beta']+=1; continue
                        fids,nfs,outs=faces_of(s_)
                        reg=region(fids,outs,Ws.E,[fids[2*e] for e in beta],set(beta))
                        # faces of s -> faces of S
                        pD=lambda d: 2*pi[d>>1]+(d&1)
                        hatp=set()
                        cycs=defaultdict(list)
                        for d,f in enumerate(fids): cycs[f].append(d)
                        for f in reg:
                            hatp.add(fidS[pD(cycs[f][0])])
                        # M^ faces: faces of s not in reg (not outer)
                        hat=set(fidS[pD(cycs[f][0])] for f in range(nfs) if f!=outs and f not in reg)
                        key=('k>=0' if k>=0 else 'k<=0')+(' left' if left else ' right')
                        st['inst '+key]+=1
                        for nm,F in (('old',oldf),('hatp',hatp),('hat',hat)):
                            inL=len(F&Lf); inR=len(F&Rf); tot=len(F)
                            st[key+' '+nm+' faces: total']+=tot
                            st[key+' '+nm+' in L']+=inL; st[key+' '+nm+' in R']+=inR
                        st[key+' old&hatp overlap']+=len(oldf&hatp)
                        # faces of S not classified
                        allf=set(range(nfS))-{outS}
                        st[key+' unclassified']+=len(allf-oldf-hatp-hat)
                        st[key+' faces in neither L nor R']+=len(allf-Lf-Rf)
    return st
if __name__=='__main__':
    st=run(int(sys.argv[1]),int(sys.argv[2]),['A','B','C','F'],4,int(sys.argv[3]))
    for k in sorted(st): print(k,st[k])
