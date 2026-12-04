"""Check two local hypotheses and construct total colourings on sample clique sums."""
from itertools import combinations, permutations
def edge(x,y):return tuple(sorted((x,y)))
def cycle(seq):return {edge(i,j) for i,j in zip(seq,seq[1:]+seq[:1])}
def rename(graph,ids):return {edge(ids[a],ids[b]) for a,b in graph}
def all_cycles(graph):
    vertices=set(sum((list(e) for e in graph),[]))
    adj={v:{w for e in graph if v in e for w in e if w!=v} for v in vertices}
    def paths(s,path):
        for w in adj[path[-1]]:
            if w==s and len(path)>=3 and path[1]<path[-1]:
                yield tuple(path)
            if w>s and w not in path: yield from paths(s,path+[w])
    return [q for s in vertices for q in paths(s,[s])],adj
def eight(graph,adj):
    atoms=list(adj)+sorted(graph)
    conflicts={x:set() for x in atoms}
    for x in adj:
        for y in adj[x]:conflicts[x].add(y)
        incident=[e for e in graph if x in e]
        conflicts[x].update(incident)
        for e in incident:
            conflicts[e].add(x)
            conflicts[e].update(f for f in incident if f!=e)
    assignment={}
    def solve():
        if len(assignment)==len(atoms):return True
        def forbidden(x):return {assignment[y] for y in conflicts[x] if y in assignment}
        x=max((v for v in atoms if v not in assignment),key=lambda y:(len(forbidden(y)),len(conflicts[y])))
        for c in set(range(8))-forbidden(x):
            assignment[x]=c
            if solve():return True
        assignment.pop(x,None)
        return False
    assert solve()
    assert all(assignment[a]!=assignment[b] for a in conflicts for b in conflicts[a])
    return len(set(assignment.values()))
def check(name,graph):
    cycles,adj=all_cycles(graph)
    odd=[q for q in cycles if len(q)>=5 and len(q)%2==1]
    assert all(any(edge(q[i-1],q[(i+1)%len(q)]) not in graph for i in range(len(q))) for q in odd)
    count=0
    for p in (q for q in odd if len(q)==5):
        for r in odd:
            if len(r)>9 or set(p)&set(r):continue
            def assign(i,selected):
                if i==5:
                    yield tuple(selected);return
                for k in range(len(r)):
                    if k not in selected and edge(p[i],r[k]) in graph: yield from assign(i+1,selected+[k])
            for f in assign(0,[]):
                assert any((f[i]-f[(i+1)%5])%len(r) in (1,len(r)-1) for i in range(5))
                count+=1
    print(f"{name}: |V|={len(adj)}, max degree={max(map(len,adj.values()))}, long odd rims={len(odd)}, five-spoke layouts={count}, explicit total colouring uses {eight(graph,adj)} colours.")
v8=cycle(list(range(8)))|{(i,i+4) for i in range(4)}
# Removing the 3--7 chord gives a utility subdivision. Its six branch vertices
# run in ring order, and the three surviving diameters join opposite ones.
branch=(0,1,2,4,5,6)
assert all(edge(branch[i],branch[i+3]) in v8 for i in range(3))
k4=set(combinations(range(4),2))
k33={(i,j) for i in range(3) for j in range(3,6)}
for name,g in [('Wagner graph',v8),('two Wagner graphs sharing one vertex',v8|rename(v8,[0]+list(range(8,15)))),
               ('Wagner graph and tetrahedron sharing an edge',v8|rename(k4,[0,1,8,9])),
               ('three tetrahedra sharing a triangle with its edges deleted',k33),
               ('pentagonal prism',cycle(list(range(5)))|cycle(list(range(5,10)))|{(i,i+5) for i in range(5)})]:
    check(name,g)
