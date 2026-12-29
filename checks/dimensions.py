"""Integer minors and ranks of the higher-dimensional observer map."""
from itertools import product


def check_higher_dimensions():
    from itertools import combinations, combinations_with_replacement

    def rank_mod(rows,p=101):
        # A nonzero pivot in each independent row certifies real rank.
        A = [[x%p for x in r] for r in rows]
        m,n = len(A),len(A[0])
        k = 0
        for j in range(n):
            h = next((i for i in range(k,m) if A[i][j]),None)
            if h is None:
                continue
            A[k],A[h] = A[h],A[k]
            s = pow(A[k][j],-1,p)
            r = [x*s%p for x in A[k][j:]]
            for i in range(k+1,m):
                f = A[i][j]
                if f:
                    A[i][j:] = [(x-f*y)%p for x,y in zip(A[i][j:],r)]
            k += 1
            if k == m:
                break
        return k

    def witness(rows):
        r = [*range(2,15),17,18,*range(20,25),26,28,30,31,33,34,37,38,
             *range(40,45),48,50]
        c = [*range(1,22),*range(23,27),*range(35,45)]
        A = [[rows[i-1][j-1] for j in c] for i in r]
        p,sign = 1,1
        for k in range(len(r)-1):
            h = next(i for i in range(k,len(r)) if A[i][k])
            if h!=k:
                A[k],A[h] = A[h],A[k]
                sign = -sign
            for i in range(k+1,len(r)):
                for j in range(k+1,len(r)):
                    x = A[k][k]*A[i][j]-A[i][k]*A[k][j]
                    assert x%p == 0
                    A[i][j] = x//p
            p = A[k][k]
        return sign*A[-1][-1]

    def kn(A,B,i,j,k,l):
        return (A[i][k]*B[j][l]+A[j][l]*B[i][k]
                -A[i][l]*B[j][k]-A[j][k]*B[i][l])

    def spatial(a,b):
        # Self-dual / anti-self-dual spatial tensors with spectra
        # a * (1,1,-2) and b * (1,1,-2), using unnormalized 2-forms.
        forms = []
        for sign,factor in ((1,a),(-1,b)):
            for i,w in enumerate((1,1,-2)):
                M = [[0]*5 for _ in range(5)]
                j,k = 2+((i+1)%3),2+((i+2)%3)
                M[1][2+i],M[2+i][1] = 1,-1
                M[j][k],M[k][j] = sign,-sign
                forms.append((w*factor,M))
        return lambda i,j,k,l: sum(w*m[i][j]*m[k][l] for w,m in forms)

    def generic_tensor(d,G):
        # Start with a sum of squares of simple two-forms and remove
        # its Ricci part. All arithmetic prior to rank reduction is integral.
        I = range(d)
        forms = []
        for h in range(2*d):
            a,b = [[pow((2*h+j)*d+i+1,7,31) for i in I] for j in range(2)]
            forms.append([[a[i]*b[j]-b[i]*a[j] for j in I] for i in I])
        def R(i,j,k,l):
            return sum(m[i][j]*m[k][l] for m in forms)
        U = [[sum(G[j][j]*R(i,j,k,j) for j in I) for k in I] for i in I]
        scalar = sum(G[i][i]*U[i][i] for i in I)
        S = [[(d-1)*U[i][j]-scalar*G[i][j]//2 for j in I] for i in I]
        return lambda i,j,k,l: (d-1)*(d-2)*R(i,j,k,l)-kn(S,G,i,j,k,l)

    def gradients(d,C,G):
        I = range(d)
        W = [[[[C(i,j,k,l) for l in I] for k in I] for j in I] for i in I]
        assert all(sum(G[j][j]*W[i][j][k][j] for j in I)==0
                   for i,k in product(I,repeat=2))
        assert all(W[i][j][k][l]+W[i][k][l][j]+W[i][l][j][k]==0
                   for i,j,k,l in product(I,repeat=4))
        pairs = list(combinations_with_replacement(combinations(I,2),2))
        # Nonnegative spatial multi-indices of total degree at most four.
        for r in combinations_with_replacement(I,4):
            q = [5]+[r.count(i) for i in range(1,d)]
            y = [-5]+q[1:]
            q2 = sum(t*u for t,u in zip(q,y))
            support = [i for i in I if q[i]]
            E = [[sum(W[i][j][k][l]*q[j]*q[l]
                      for j in support for l in support) for k in I] for i in I]
            B = [[(d-2)*y[i]*y[j]-q2*G[i][j] for j in I] for i in I]
            row = [kn(E,B,i,j,k,l) for (i,j),(k,l) in pairs]
            yield E,row

    for d in range(5,10):
        G = [[int(i==j)*(1 if i else -1) for j in range(d)] for i in range(d)]
        if d == 5:
            f0,f1 = spatial(1,3),spatial(3,1)
            M = [[0]*5 for _ in range(5)]
            M[1][3]=M[3][1]=M[2][4]=M[4][2]=2
            for i,j in product(range(1,5),repeat=2):
                for f,c in ((f0,-10),(f1,2)):
                    assert sum(f(i,k,j,l)*M[k][l] for k,l in
                               product(range(1,5),repeat=2)) == c*M[i][j]
            t0,t1 = [list(gradients(5,f,G)) for f in (f0,f1)]
            for (A,_),(B,_) in zip(t0,t1):
                assert sum(x*x for r in A for x in r)==sum(x*x for r in B for x in r)
            det = (2**92)*(3**61)*(5**20)*(13**2)*(23**4)
            for t,sigma in ((t0,1),(t1,-1)):
                rows = [r for E,r in t]
                assert witness(rows) == sigma*det
                assert rank_mod(rows)==35
            print("D=5: both rank-35 determinants and the electric ratio -5 passed")
        C = generic_tensor(d,G)
        rank = rank_mod([r for E,r in gradients(d,C,G)])
        assert rank == d*(d+1)*(d+2)*(d-3)//12
        print("D =",d,"quartic derivative rank at a test tensor:",rank)
