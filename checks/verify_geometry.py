"""Independent checks of the four cyclic-order classes and every Lean short-rim certificate."""
import ast
import itertools as it
import re
from collections import Counter
from pathlib import Path

def edges(cycle):
    return {tuple(sorted(pair)) for pair in zip(cycle, cycle[1:]+cycle[:1])}

def edge(x,y):
    return min(x,y),max(x,y)

def verify_model(graph, rows):
    assert len(rows)==5 and all(rows)
    sets=[set(row) for row in rows]
    for group in sets:
        reached={min(group)}
        while True:
            new=reached|{b for a in reached for b in group if edge(a,b) in graph}
            if new==reached:break
            reached=new
        assert reached==group
    for first,second in it.combinations(sets,2):
        assert first.isdisjoint(second)
        assert any(edge(a,b) in graph for a in first for b in second)

def orbit(word):
    return min(tuple((sign*word[(offset+direction*i)%5]+shift)%5 for i in range(5))
               for offset in range(5) for direction in (1,-1)
               for sign in (1,-1) for shift in range(5))

def verify_orders():
    natural=(0,1,2,3,4)
    counts=Counter(orbit(q) for q in it.permutations(range(5)))
    table={(0,1,2,4,3):[[0,1],[2,3],[6,7],[5,8],[4,9]],
           (0,1,3,4,2):[[0,1],[2,3],[5,7],[6,8],[4,9]],
           (0,2,4,1,3):[[i,5+i] for i in range(5)]}
    assert counts=={natural:10,(0,1,2,4,3):50,(0,1,3,4,2):50,(0,2,4,1,3):10}
    for q,model in table.items():
        graph=edges(natural)|edges(tuple(5+i for i in q))|{(i,5+i) for i in natural}
        verify_model(graph,model)
    print("All 120 labelled orders give 12 undirected cyclic orders in orbits of sizes 1, 5, 5, 1.")
    print("All three incompatible representatives have five connected, pairwise adjacent disjoint branch sets.")

def lean_array(text, name):
    match=re.search(r"^private def "+name+r" : Array [^\n]+? := (\#\[.*?\])\n\n",text,re.M|re.S)
    assert match,name
    return ast.literal_eval(match.group(1).replace("#[","["))

def verify_short():
    source=(Path(__file__).resolve().parents[1]/"lean/Closure/FiveLinks.lean").read_text()
    certificates=lean_array(source,"certificates")
    used=set()
    for n,expected in ((5,2),(7,40),(9,340)):
        index=list(it.chain.from_iterable(lean_array(source,"links"+str(n))))
        assert len(index)==n**4
        layouts=bad=0
        for tail in it.permutations(range(1,n),4):
            ends=(0,)+tail
            layouts+=1
            common=any(edge(ends[i],ends[(i+1)%5]) in edges(tuple(range(n))) for i in range(5))
            if common:continue
            bad+=1
            key=sum(value*n**position for position,value in enumerate(tail))
            number=index[key]
            assert number>0 and number not in used
            used.add(number)
            model=certificates[number]
            graph=edges(tuple(range(5)))|edges(tuple(range(5,5+n)))|{(i,5+j) for i,j in enumerate(ends)}
            assert all(0<=v<5+n for row in model for v in row)
            verify_model(graph,model)
        assert bad==expected
        print(f"Target length {n}: {layouts} injective rooted layouts, {bad} without a common gap; all certificates verified.")
    assert used==set(range(1,len(certificates)))

def verify_square():
    for n in range(5,102,2):
        graph=edges(tuple(range(n)))|{edge(i,(i+2)%n) for i in range(n)}
        verify_model(graph,[[0],[1],[2],list(range(3,n,2)),list(range(4,n,2))])
    print("Odd-cycle square formula cross-checked for all 49 odd lengths from 5 through 101.")
    print("The unbounded length statement is proved symbolically in OddRimGap.lean.")

if __name__=="__main__":
    if not __debug__:raise SystemExit("Run without Python's -O flag.")
    verify_orders()
    verify_short()
    verify_square()
