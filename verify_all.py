"""Exact finite triage for a hypothetical 13-block (54,28,3)-covering.

The search uses necessary conditions only. In particular, a surviving
row-marginal LP does not realize a covering. No third-party modules are needed.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def verify_cover(blocks, points, size, strength):
    require(len(blocks) == len(set(blocks)), "non-distinct witness blocks")
    ground = set(range(points))
    require(all(len(b) == size and b <= ground for b in blocks), "invalid witness block")
    count = 0
    for subset in combinations(range(points), strength):
        require(any(all(x in block for x in subset) for block in blocks), subset)
        count += 1
    return count


def baseline():
    part = [j for j, size in enumerate((7, 7, 7, 7, 7, 7, 6, 6)) for _ in range(size)]
    blocks = []
    for normal, side in product(range(1, 8), range(2)):
        b = {x for x, part_index in enumerate(part) if (normal & part_index).bit_count() % 2 == side}
        b.update(sorted(set(range(54)) - b)[:28 - len(b)])
        blocks.append(frozenset(b))
    triples = verify_cover(blocks, 54, 28, 3)
    groups = [set(range(start, end)) for start, end in ((0, 14), (14, 27), (27, 40), (40, 53))]
    link = []
    for a, b in combinations(groups, 2):
        union = a | b
        union.update(sorted(set(range(53)) - union)[:27 - len(union)])
        link.append(frozenset(union))
    pairs = verify_cover(link, 53, 27, 2)
    require((len(blocks), triples, len(link), pairs) == (14, 24804, 6, 1378), "witness totals")

    # Five link blocks force a degree-2 point. Its two blocks cover all 53
    # points, leaving two exclusive 26-sets. Three blocks cannot cover their cross-pairs.
    require(27 < 53 and 5*27 < 3*53 and 3*(27**2//4) < 26**2, "link lower bound")
    require(7*54-13*28 == 14 and 7*54-12*28 == 42 > 24, "degree and small-family rank")
    print(f"Witnesses: {triples} triples, {pairs} link pairs; C(53,27,2)=6.")


def loss(a, neither):
    return (196 - a*(28-a)) if neither else (182 - a*(27-a))


def local_profiles():
    """Enumerate all trace tuples modulo permutations within each block class."""
    profiles = {}
    minima = {}
    endpoint = {b: [(xs, sum(xs), sum(loss(x, False) for x in xs))
                    for xs in combinations_with_replacement(range(1, 27), b)]
                for b in range(2, 6)}
    neither = {b: [(xs, sum(xs), sum(loss(x, True) for x in xs))
                   for xs in combinations_with_replacement(range(2, 27), b)]
               for b in range(4)}
    for b in range(4):
        minimum = None
        tight = []
        for ep, epsum, eploss in endpoint[5-b]:
            for ne, nesum, neloss in neither[b]:
                if epsum + nesum < 78:
                    continue
                d = eploss + neloss
                if minimum is None or d < minimum:
                    minimum = d
                if d <= 20:
                    tight.append((ep, ne, epsum+nesum, d))
        profiles[b] = tight
        minima[b] = minimum
    return minima, profiles


def four_low_points(board):
    """Test a relaxation for four unpartnered low points on the same side."""
    choices = []
    for block_ids in combinations(range(11), 5):
        surplus = sum(board[j] for j in block_ids) - 78
        if 0 <= surplus <= 3:
            choices.append((sum(1 << j for j in block_ids), surplus))

    def search(start, selected):
        if len(selected) == 4:
            return True
        # A support can repeat. Distinct points still pay the shared-pair excess.
        for i in range(start, len(choices)):
            mask, debit = choices[i]
            updated = []
            for old_mask, old_debit in selected:
                overlap = (old_mask & mask).bit_count()
                if overlap < 2 or old_debit + overlap - 2 > 3:
                    break
                debit += overlap - 2
                updated.append((old_mask, old_debit + overlap - 2))
            else:
                if debit <= 3 and search(i, updated + [(mask, debit)]):
                    return True
        return False

    return search(0, [])


def saturation():
    need = 3*26**2
    initial = [(u, w, b) for b in range(14) for u in range(4, b-1)
               for w in range(u, b-1-u)]
    small_cap = max(196*(b-2)-14*(u+w)+u*w for u, w, b in initial if b <= 12)
    require(small_cap == 1864 < need, ("small saturated family", small_cap))
    aggregate = {}
    refined = {}
    separated = {}
    for u, w, b in initial:
        if b != 13:
            continue
        cap = 196*11-14*(u+w)
        if cap+u*w < need:
            continue
        aggregate[u,w] = cap+u*w-need
        # Another saturated partner loses 182−26, more than the aggregate slack.
        require(cap+u*w-(182-26) < need, ("saturated matching", u, w))
        # Each opposite endpoint block meets the u blocks in at least 2*27.
        # An assigned intersection has size 2 instead of the available 27.
        assigned = min(w*(27*(u-2)//25), u*(27*(w-2)//25))
        if cap+assigned < need:
            continue
        refined[u,w] = cap+assigned-need
        # A same-side saturated pair forces a neither block with two points
        # on that side and all 26 on the other. Rebase at any saturated pair:
        # no support block can contain another saturated pair wholly in one side.
        require(cap+assigned-(196-2*26) < need, ("saturated separation", u, w))
        if cap+min(u,w) >= need:
            separated[u,w] = cap+min(u,w)-need
    require(separated == {(4,4): 20, (4,5): 6}, separated)
    require(all(14-2*(1+min(u,w)) >= 4 for u,w in separated), "four unpartnered lows")
    minima, profiles = local_profiles()
    require(minima == {0: 22, 1: 20, 2: 18, 3: 16}, minima)
    require(min(minima[b] for b in range(3)) > separated[4,5], "(4,5) closes")
    for tight in profiles.values():
        for ep, ne, _, _ in tight:
            require(min(ep+ne) >= 14 and max(ep+ne) <= 17 and ne.count(14) <= 1,
                    ("tight traces", ep, ne))
    # Opposite-side low points can share no endpoint block (27 < 14+14).
    # They share at most one neither block (only a 14/14 split qualifies).
    # Pair multiplicity >=3 forces all four low points to be on one side.
    #
    # Drop unused traces to 14, which costs zero, then sort within each class.
    # This can only relax the global loss constraint. Two chosen points always
    # share their one initial block, so residual overlap j spends j-2 excess.
    boards = 0
    for ep in combinations_with_replacement(range(14,18), 8):
        for ne in combinations_with_replacement(range(14,18), 3):
            if sum(loss(a, False) for a in ep)+sum(loss(a, True) for a in ne) <= 20:
                boards += 1
                require(not four_low_points(ep+ne), ("four-point survivor", ep, ne))
    require(boards == 228, ("global board total", boards))
    print("Saturation initial slack:", aggregate, "after matching:", refined)
    print("One-point minima by neither count:", minima)
    for b, tight in profiles.items():
        print(f"  neither={b}, local profiles (endpoint, neither, trace sum, loss): {tight}")
    print(f"(4,5) closed by 18 > 6. (4,4) closed by four points: 0 of {boards} boards.")


def rank_cases():
    raw = defaultdict(list)
    cases = defaultdict(list)
    for u in range(1, 7):
        for eta in range(13-2*u):
            for p in range(13-2*u-eta):
                lower = max(0, 40-2*eta-3*p)
                upper = min(40-eta, 8*2**(u-1), 28 if u <= 3 else 32 if u == 4 else 40)
                if lower > upper:
                    continue
                raw[u].append((eta, p, lower, upper))
                # A positive excess or deficit certifies an omitted high point.
                if eta or p:
                    upper = min(upper, 39-eta)
                if lower <= upper:
                    cases[u].append((eta, p, lower, upper))
    require({u: len(v) for u,v in cases.items()} == {2: 1, 3: 12, 4: 7, 5: 6, 6: 1}, cases)
    print("Rank intervals (eta, p, lower F, upper F):", dict(raw))
    print("Refined intervals after nonempty exceptions:", dict(cases))
    return cases


def inverse(matrix):
    """Gauss–Jordan with exact pivot tests; check the resulting inverse."""
    n = len(matrix)
    work = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if work[i][j]), None)
        require(pivot is not None, ("singular Gram matrix", j))
        work[j], work[pivot] = work[pivot], work[j]
        value = work[j][j]
        work[j] = [x/value for x in work[j]]
        for i in range(n):
            if i != j and work[i][j]:
                value = work[i][j]
                work[i] = [a-value*b for a,b in zip(work[i], work[j])]
    out = [r[n:] for r in work]
    require(all(sum(matrix[i][k]*out[k][j] for k in range(n)) == (i == j)
                for i,j in product(range(n), repeat=2)), "inverse verification")
    return out


def bilinear(x, matrix, y):
    return sum(a*sum(m*b for m,b in zip(row,y)) for a,row in zip(x,matrix))


@lru_cache(maxsize=None)
def gram_norm(low, high, excess_edges):
    degrees = [6]*low+[7]*high
    gram = [[d if i == j else 3 for j in range(len(degrees))]
            for i,d in enumerate(degrees)]
    for i,j in excess_edges:
        gram[i][j] += 1
        gram[j][i] += 1
    # The diagonal minus the constant all-ones term strictly dominates
    # the row sums of any off-diagonal excesses tested here.
    require(all(d-3 > sum(gram[i][j]-3 for j in range(len(gram)) if j != i)
                for i,d in enumerate(degrees)), (degrees, excess_edges))
    return bilinear(degrees, inverse(gram), degrees)


def small_coranks(cases):
    require(cases[2] == [(0,8,16,16)], cases[2])
    # Equality in charging gives every positive deficit 3. Both high fibres
    # have size 8, and their external excess is 2, so they also meet in 3.
    require(7*(28-8)-3*(54-8) == 2 < 8, "eight-point fibre")
    value = gram_norm(11,2,())
    require(value != 13, value)
    print("Corank 2 Gram norm:", value)

    three_supports = {}
    three_support_norms = set()
    for eta,p,lo,hi in cases[3]:
        for f in range(lo,hi+1):
            # A full square has c constant-one and c−1 constant-zero columns.
            # A low row uses equally many of them. Compare capacities.
            require(all((c-1)*(f+eta-12) > c*(28-f) for c in range(3,8)), (eta,p,f))
            if f <= 24:
                require(f > 16, (eta,p,f))
                key = (3,eta,p,f)
                require(eta+p == 6, ("three-support tight rank", key))
                sizes = [xs for xs in combinations_with_replacement(range(1,9),3) if sum(xs) == f]
                require(bool(sizes), key)
                for fs in sizes:
                    for a,b in combinations(fs, 2):
                        # A high fibre of size a has excess 34−4a available
                        # outside it. An extra intersection spends b (and conversely).
                        require(34-4*a < b or 34-4*b < a, ("high fibre pair", fs, a, b))
                m_max = (f-(40-2*eta-3*p))//2
                edges = tuple(combinations(range(p),2))
                norms = {gram_norm(10,3,es)
                         for m in range(m_max+1) for es in combinations_with_replacement(edges,m)}
                require(norms and 13 not in norms, (key,norms))
                three_support_norms.update(norms)
                three_supports[key] = sizes
    print("Corank 3 four-support cases closed by binary-square incidence.")
    print("Corank 3 three-support candidates and fibre sizes:", three_supports)
    print("Corank 3 three-support Gram norms:", tuple(map(str,sorted(three_support_norms))))

    open4, gram4 = [], {}
    for eta,p,lo,hi in cases[4]:
        for f in range(lo,hi+1):
            if eta+p != 4 or f != 32:
                open4.append((4,eta,p,f))
                continue
            # Positive low rows need not meet in exactly 3. If m is their
            # total pair excess, the sum of their deficits is 3p−2m.
            # The f=32 charge needs at least 2p deficits, hence m <= p//2.
            edges = tuple(combinations(range(p),2))
            norms = set()
            for m in range(p//2+1):
                for excess in combinations_with_replacement(edges,m):
                    norms.add(gram_norm(9,4,excess))
            require(norms and 13 not in norms, (eta,p,f,norms))
            gram4[4,eta,p,f] = tuple(sorted(norms))
    print("Corank 4 closed Gram norms:", {k: tuple(map(str,v)) for k,v in gram4.items()})
    print("Corank 4 baseline open (u,eta,p,F):", open4)
    norms = set()
    for _,eta,p,f in open4:
        if eta+p < 4:
            # Rank slack 1 leaves one zero-deficit row outside the kernel twin
            # components. Its three units of weighted excess touch positive
            # rows, so total deficit is <=3p−3.
            require(eta+p == 3 and 40-eta-f > eta+3*p-3, (eta,p,f))
            continue
        # In the no-common-block branch there are four high fibres. Enumerate
        # their sizes and all pair excesses under their exact external budgets.
        m_max = (f-(40-2*eta-3*p))//2
        low_pairs = tuple(combinations(range(p),2))
        high_pairs = tuple(combinations(range(4),2))
        for sizes in combinations_with_replacement(range(1,9),4):
            if sum(sizes) != f:
                continue
            cap = [34-4*d for d in sizes]
            bounds = [min(cap[i]//sizes[j],cap[j]//sizes[i]) for i,j in high_pairs]
            for weights in product(*(range(k+1) for k in bounds)):
                spend = [0]*4
                for (i,j),k in zip(high_pairs,weights):
                    spend[i] += k*sizes[j]
                    spend[j] += k*sizes[i]
                if any(x>y for x,y in zip(spend,cap)):
                    continue
                high_edges = tuple((9+i,9+j) for (i,j),k in zip(high_pairs,weights)
                                   for _ in range(k))
                for m in range(m_max+1):
                    for low_edges in combinations_with_replacement(low_pairs,m):
                        value = gram_norm(9,4,low_edges+high_edges)
                        require(value != 13, (f,sizes,low_edges,high_edges,value))
                        norms.add(value)
        if f <= 28:
            # A common block equals the 28 regular points, hence t=0, a=28.
            require((eta,p,f,m_max) == (0,4,28,0), "common block branch")
            inv,h,center_norm,dim = covariance_geometry(9,0)
            bit = (0,)*9+(1,)
            g = bilinear(bit,inv,h)
            q = 1-bilinear(bit,inv,bit)
            trace = 28*(7-center_norm)
            lower = trace-34*(dim-1)
            require((dim,trace,g,q,lower) == (3,Fraction(966,11),Fraction(8,11),
                                            Fraction(6,11),Fraction(218,11)), "common block geometry")
            require(28*(1-g)**2 == Fraction(252,121) < lower*q == Fraction(1308,121),
                    "common block covariance")
    print("Corank 4 residual branches all closed. Four-fibre norms:", tuple(map(str,sorted(norms))))
    print("Corank 4 common-block variance 252/121 is below its lower bound 1308/121.")


def covariance_geometry(low, e):
    """Return inverse augmented Gram, normal coordinates, and trace constants."""
    g = [[6 if i == j else 3 for j in range(low)] + [6] for i in range(low)]
    g.append([6]*low+[13])
    if e:
        g[0][1] += e
        g[1][0] += e
    inv = inverse(g)
    normal = (3,)*low+(7,)
    center_norm = bilinear(normal, inv, normal)
    require(center_norm >= 3, ("nonnegative excess Gram bound", low, e))
    # The augmented Gram is positive definite: the low Gram is SPD
    # (3I+3J plus the pair perturbation e<3), and the Schur complement
    # for the ones vector is the reciprocal of the last diagonal of the inverse.
    require(inv[-1][-1] > 0, ("augmented Gram Schur complement", low, e))
    # P = I−Wᵀ(WWᵀ)⁻¹W, so its trace is 13 minus the rank of W.
    dim = 12-low
    return inv, normal, center_norm, dim


def col_geometry(low, p, e, t, singleton_bits, geometry):
    inv, normal, _, _ = geometry
    # Twin rows have identical Gram parameters, so their order is immaterial.
    rest = t-sum(singleton_bits)
    column = singleton_bits+(1,)*rest+(0,)*(low-p-rest)+(1,)
    q = 1-bilinear(column, inv, column)
    center = bilinear(column, inv, normal)
    if e == 0:
        expected = ((Fraction(t*t-9*t+36,63), Fraction(15-t,21)) if low == 8 else
                    (Fraction(t*t-8*t+36,60), Fraction(14-t,20)))
        require((q,center) == expected, (low,t,q,center))
    return q,center,column


def variance(n, count, center):
    return count*(1-2*center)+n*center**2


@lru_cache(maxsize=None)
def moments(values, count, first, second):
    # Complete sorted multiset scan, with exact moment remainders.
    if not values:
        return ((),) if count == first == second == 0 else ()
    t = values[0]
    return tuple((t,)*k + tail for k in range(count+1)
                 if k*t <= first and k*t*t <= second
                 for tail in moments(values[1:], count-k, first-k*t, second-k*t*t))


def row_types(items, degree, weighted):
    """Enumerate selection counts by identical column value."""
    if not items:
        if degree == weighted == 0:
            yield ()
        return
    value, size = items[0]
    for k in range(min(degree,size)+1):
        if value*k <= weighted:
            for tail in row_types(items[1:],degree-k,weighted-value*k):
                yield (k,)+tail


def marginal_solution(n, rows, bounds, branches=(), *, force_certificate=False):
    """Phase I simplex over Fraction, checked by a witness or a Farkas vector.

    Variables count normal row types, relaxed to nonnegative rationals.
    Each marginal range becomes an equality with a nonnegative slack.
    The artificial identity gives a feasible starting basis.
    """
    if not rows and not force_certificate:
        return None
    coefficients = [[1]*len(rows)]
    rhs = [n]
    slacks = {}

    def add_range(column, lo, hi):
        coefficients.append(column)
        rhs.append(hi)
        if lo != hi:
            slacks[len(rhs)-1] = 1
            if lo:
                coefficients.append(column.copy())
                rhs.append(lo)
                slacks[len(rhs)-1] = -1

    for k,(lo,hi) in enumerate(bounds):
        column = [row[k] for row in rows]
        if not force_certificate and (min(column)*n > hi or max(column)*n < lo):
            return None
        add_range(column,lo,hi)
    for k,lo,hi in branches:
        add_range([int(j == k) for j in range(len(rows))],lo,hi)

    real_count = len(rows)+len(slacks)
    for i, row in enumerate(coefficients):
        row.extend(slacks[j] if j == i else 0 for j in slacks)
    m = len(rhs)
    table = [[Fraction(x) for x in coefficients[i]+[int(i == j) for j in range(m)]+[rhs[i]]]
             for i in range(m)]
    basis = [real_count+j for j in range(m)]
    costs = [sum(row[j] for row in table) - (j >= real_count)
             for j in range(real_count+m)]
    objective = -sum(rhs)
    while True:
        column = next((j for j,value in enumerate(costs) if value > 0), None)
        if column is None:
            break
        eligible = [(row[-1]/row[column], basis[i], i)
                    for i,row in enumerate(table) if row[column] > 0]
        require(eligible, "unbounded phase-I objective")
        _,_,i = min(eligible)  # Bland's tie rule
        pivot = table[i][column]
        new_row = [x/pivot for x in table[i]]
        table[i] = new_row
        basis[i] = column
        for k,row in enumerate(table):
            if k != i and row[column]:
                factor = row[column]
                table[k] = [x-factor*y for x,y in zip(row,new_row)]
        factor = costs[column]
        costs = [x-factor*y for x,y in zip(costs,new_row[:-1])]
        objective += factor*new_row[-1]

    if objective == 0:
        solution = [Fraction(0)]*real_count
        for i,j in enumerate(basis):
            require(table[i][-1] >= 0, "negative phase-I basis")
            if j < real_count:
                solution[j] = table[i][-1]
            else:
                require(table[i][-1] == 0, "positive artificial variable")
        require(all(sum(a*x for a,x in zip(row,solution)) == b
                    for row,b in zip(coefficients,rhs)), "LP witness mismatch")
        return solution[:len(rows)]
    dual = [-1-costs[j] for j in range(real_count,real_count+m)]
    require(sum(y*b for y,b in zip(dual,rhs)) == objective < 0 and
            all(sum(y*row[j] for y,row in zip(dual,coefficients)) >= 0
                for j in range(real_count)), "LP Farkas mismatch")
    return None


def exact_marginals(n, rows, bounds, *, integral=False, limits=None, conflicts=()):
    """Check grouped column totals. Optionally require integral row multiplicities."""
    if not integral:
        return marginal_solution(n,rows,bounds) is not None

    def split(branch):
        sol = marginal_solution(n,rows,bounds,tuple((i,*limits) for i,limits in branch.items()))
        if sol is None:
            return False
        for i,j in conflicts:
            if sol[i] > 0 and sol[j] > 0:
                return any(split(branch | {k:(0,0)}) for k in (i,j)
                           if branch.get(k,(0,n))[0] == 0)
        fractional = [i for i,x in enumerate(sol) if x.denominator != 1]
        if not fractional:
            return True
        i = max(fractional,key=lambda i: min(sol[i]%1,1-sol[i]%1))
        lo,hi = branch.get(i,(0,n))
        floor = sol[i].numerator//sol[i].denominator
        return split(branch | {i:(lo,floor)}) or split(branch | {i:(floor+1,hi)})

    initial = {i:(0,c) for i,c in enumerate(limits or ()) if c < n}
    return split(initial)


def check_patterns(n, low, second, a_options, special=None, *, integral=False):
    candidates = moments(tuple(sorted(a_options)),13,6*low,second)
    survivors = []
    for ts in candidates:
        if special is not None and not special(ts):
            continue
        items = sorted(Counter(ts).items())
        types = tuple(row_types(items,7,3*low))
        bounds = [(size*min(a_options[t]),size*max(a_options[t])) for t,size in items]
        if exact_marginals(n,types,bounds,integral=integral):
            survivors.append(ts)
    return candidates, tuple(survivors)


def exception_profiles(eta, p, e, r):
    """Exact degree and positive-singleton excess profiles, up to row permutations."""
    target = (eta,)+(3-e,)*p
    types = tuple(x for x in product(*(range(t+1) for t in target)) if any(x))
    return tuple(xs for xs in combinations_with_replacement(types,r)
                 if tuple(map(sum,zip(*xs))) == target)


def uniform_high_options(p, e, n, profile, geom, normal_lower):
    """Use all degree-seven rows, even the ones exceptional at a low singleton."""
    inv,_,center_norm,dim = geom
    # Over the twins and ones subspace all degree-seven high rows have
    # the same projection. Its squared norm is at least 3, hence removing
    # the larger augmented projection leaves a Gram operator <= K.
    _,_,common_norm,_ = covariance_geometry(8-p,0)
    require(common_norm >= 3, "uniform high-row Gram bound")
    exceptions = [tuple(3+i for i in x[1:])+(3,)*(8-p)+(7+x[0],) for x in profile]
    residual = [x[-1]-bilinear(x,inv,x) for x in exceptions]
    if any(x < 0 for x in residual):
        return {}, None
    degree_seven = [j for j,x in enumerate(profile) if x[0] == 0]
    trace = n*(7-center_norm)+sum(residual[j] for j in degree_seven)
    lower = trace-34*(dim-1)
    options = defaultdict(set)
    for t,singletons in product(range(9),product(range(2),repeat=p)):
        s = sum(singletons)
        if not 0 <= t-s <= 8-p:
            continue
        q,g,vec = col_geometry(8,p,e,t,singletons,geom)
        if not 0 <= q <= 1:
            continue
        centers = [bilinear(vec,inv,x) for x in exceptions]
        for xs in product(range(2),repeat=len(exceptions)):
            a = 28-2*t+s-sum(xs)
            if not 0 <= a <= n:
                continue
            # Check the original normal-row envelope, then also the envelope
            # that includes the exceptional degree-seven points.
            normal_variance = variance(n,a,g)
            if not normal_lower*q <= normal_variance <= 34*q:
                continue
            exceptional_squares = [(x-h)**2 for x,h in zip(xs,centers)]
            if any(v > q*length for v,length in zip(exceptional_squares,residual)):
                continue
            all_variance = normal_variance+sum(exceptional_squares[j] for j in degree_seven)
            if lower*q <= all_variance <= 34*q:
                options[t].add((a,singletons+xs))
    return options, trace


def tagged_row_possible(items, options, j, degree, score):
    """Fast necessary test before joint per-column checks."""
    limits = []
    for t,size in items:
        bits = {bits[j] for _,bits in options[t]}
        limits.append((size*min(bits),size*max(bits)))
    return any(all(lo <= k <= hi for k,(lo,hi) in zip(row,limits))
               for row in row_types(items,degree,score))


def block_omission_exclusion(ts, eta, p, profile):
    if (eta,p,profile,ts) != (2,0,((1,),(1,)),(0,)+(3,)*8+(6,)*4):
        return False
    items = tuple(sorted(Counter(ts).items()))
    lows = tuple(x for x in row_types(items,6,27) if x[0] == 0)
    highs = tuple(row_types(items,8,24))
    require(lows == ((0,3,3),) and set(highs) == {(0,8,0),(1,6,1)}, (lows,highs))
    # Each of four t=6 columns omits two lows. Each low is omitted once.
    # The lows of each omission pair share precisely the other three t=6
    # columns, using up their intersection of 3. An exceptional high picks
    # at most one t=6 column and misses the full intersection of its omission
    # pair (or any omission pair if it picks none).
    return True


@lru_cache(maxsize=None)
def seven_masks(ts, score):
    return tuple(sum(1 << i for i in subset) for subset in combinations(range(13),7)
                 if sum(ts[i] for i in subset) == score)


def per_column_marginals_possible(ts, options, profile, n, trials):
    """Tight e=1 case with both positive singleton lows marked."""
    groups = sorted(Counter(ts).items())
    tag_groups = []
    for t,count in groups:
        pair_bits = sorted({bits[:2] for _,bits in options[t]})
        tag_groups.append(tuple(combinations_with_replacement(pair_bits,count)))
    possible_bits = [{bits for _,bits in options[t]} for t in ts]
    normals = seven_masks(ts,24)
    for by_group in product(*tag_groups):
        tags = tuple(pair for group in by_group for pair in group)
        if any(sum(bits[j] for bits in tags) != 6 or
               sum(t*bits[j] for t,bits in zip(ts,tags)) != 28 for j in range(2)):
            continue
        singles = tuple(sum(bits[j] << i for i,bits in enumerate(tags)) for j in range(2))
        if (singles[0]&singles[1]).bit_count() != 4:
            continue
        exception_lists = []
        for _,d1,d2 in profile:
            exception_lists.append(tuple(mask for mask in seven_masks(ts,24+d1+d2)
                                          if (mask&singles[0]).bit_count() == 3+d1
                                          and (mask&singles[1]).bit_count() == 3+d2
                                          and mask&singles[0]&singles[1]))
        for exceptions in product(*exception_lists):
            if any((a&b).bit_count() < 3 for a,b in combinations(exceptions,2)):
                continue
            marked = singles+exceptions
            if any(a&b&c == 0 for a,b,c in combinations(marked,3)):
                continue
            col_tags = [tuple((mask>>i)&1 for mask in marked) for i in range(13)]
            if any(bits not in admissible for bits,admissible in zip(col_tags,possible_bits)):
                continue
            totals = [28-2*t+sum(bits[:2])-sum(bits[2:]) for t,bits in zip(ts,col_tags)]
            shared = [a&b for a,b in combinations(marked,2)]
            rows = tuple(tuple((mask>>i)&1 for i in range(13)) for mask in normals
                         if all((mask&a).bit_count() == 3 for a in singles)
                         and all((mask&b).bit_count() >= 3 for b in exceptions)
                         and all(mask&c for c in shared))
            columns = tuple(map(sum,zip(*rows)))
            if not rows or any(a > 8*k or n-a > 8*(len(rows)-k)
                               for a,k in zip(totals,columns)):
                continue
            trials.append((ts,profile,len(rows)))
            bounds = [(a,a) for a in totals]
            fibre_caps = tuple((j,0,8) for j in range(len(rows)))
            if marginal_solution(n,rows,bounds,fibre_caps) is not None:
                return True
    return False


def refine_exceptions(eta, p, e, r, n, geom, lower, patterns):
    survivors = []
    profiles = exception_profiles(eta,p,e,r)
    require(bool(profiles), ("empty exception-profile list", eta,p,e,r))
    report = []
    trials = []
    for profile in profiles:
        options, trace = uniform_high_options(p,e,n,profile,geom,lower)
        if p == 2 and e == 2:
            require(all(bits[0] == bits[1] for values in options.values() for _,bits in values),
                    ("distinct singleton check", profile))
            continue
        local = []
        for ts in patterns:
            items = sorted(Counter(ts).items())
            if any(t not in options for t,_ in items):
                continue
            if block_omission_exclusion(ts,eta,p,profile):
                continue
            if not all(tagged_row_possible(items,options,j,6,27+e) for j in range(p)):
                continue
            if not all(tagged_row_possible(items,options,p+j,7+x[0],24+sum(x[1:]))
                       for j,x in enumerate(profile)):
                continue
            rows = tuple(row_types(items,7,24))
            bounds = [(size*min(a for a,_ in options[t]),size*max(a for a,_ in options[t]))
                      for t,size in items]
            if not exact_marginals(n,rows,bounds):
                continue
            if p == 2 and e == 1 and not per_column_marginals_possible(ts,options,profile,n,trials):
                continue
            local.append(ts)
        if local:
            report.append((profile,trace,tuple(local)))
            survivors.extend(local)
    return tuple(sorted(set(survivors))), report, trials


def eliminate_non_tight_five():
    # Slack one forces exactly the kernel twin pairs and one residual
    # zero-deficit row. That row cannot send its three units of low excess to
    # a twin, so the positive rows lose at least 3 units from their budget.
    for eta,p,f in ((0,1,37),(0,1,38),(0,1,39),(1,0,38)):
        require(eta+p == 1 and (p == 0 or 40-eta-f > eta+3*p-3), (eta,p,f))
    # With slack two and no deficits, 14 vertices and nullity 6 force five
    # twin pairs and one connected 4-vertex bipartite component. Six twins
    # would leave two vertices, both of degree 3, which would be another twin.
    # The 4-vertex component has cross-edge weights 1,2,2,1 by degree 3.
    # Its rows A,B,C,D satisfy A+B=C+D; the 3 common A,B columns are common
    # to all. |A intersect C|=4 forces one AC-only column, absent from B,D.
    g = [[6 if i == j else 3 for j in range(8)]+[6] for i in range(8)]+[[6]*8+[13]]
    # Independent low basis: five twins, A,B,C.
    g[5][7]=g[7][5]=4
    g[6][7]=g[7][6]=5
    inv = inverse(g)
    require(inv[-1][-1] > 0, "rank-slack-two affine dimension")
    norm = bilinear((3,)*8+(7,),inv,(3,)*8+(7,))
    require(40*(7-norm) == 126 and norm == Fraction(77,20), "cluster fixed-center norm")
    for t in range(1,7):
        # Half of the low physical column total is t. An AC-only column
        # gives bit pattern (1,0,1) at the three cluster representatives.
        w = (1,)*(t-1)+(0,)*(6-t)+(1,0,1,1)
        q = 1-bilinear(w,inv,w)
        center = bilinear(w,inv,(3,)*8+(7,))
        require(center == Fraction(14-t,20), ("cluster column center", t))
        require(variance(40,28-2*t,center) >= Fraction(91,10) >
                Fraction(51,10) >= 34*q, ("AC-only contradiction", t,q))
    print("Corank 5 baseline non-tight: (5,0,0,40), (5,0,1,37..39), (5,1,0,38).")
    print("All closed by slack-one charging or the required AC-only column: V>=91/10 > 34q<=51/10.")


@lru_cache(maxsize=None)
def normal_link_profiles(count):
    # Each low representative restricts to a triple inside the seven columns
    # of a normal high row. The triples are pairwise intersecting by triple
    # coverage on that high point and two distinct lows. Fix the first triple
    # by permuting columns, then exhaust multisets, including repeated masks.
    masks = sorted(sum(1<<i for i in xs) for xs in combinations(range(7),3))
    found = set()

    def scan(remaining, choices, degrees):
        if not remaining:
            found.add(tuple(sorted(degrees)))
            return
        for j,mask in enumerate(choices):
            scan(remaining-1,[m for m in choices[j:] if m&mask],
                 tuple(x+((mask>>i)&1) for i,x in enumerate(degrees)))

    scan(count-1,[m for m in masks if m&masks[0]],(1,1,1,0,0,0,0))
    return frozenset(found)


def corank_six_filters(candidates, options, n):
    link = normal_link_profiles(7)
    require(len(link) == 152, "normal high restriction profiles")
    after_low = after_link = 0
    survivors = []
    for ts in candidates:
        items = tuple(sorted(Counter(ts).items()))
        low_rows = tuple(row_types(items,6,24))
        low_totals = [(t*size,t*size) for t,size in items]
        if not exact_marginals(7,low_rows,low_totals,integral=True):
            continue
        after_low += 1
        rows = tuple(row for row in row_types(items,7,21)
                     if tuple(t for (t,_),c in zip(items,row) for _ in range(c)) in link)
        totals = [(size*min(options[t]),size*max(options[t])) for t,size in items]
        if not exact_marginals(n,rows,totals,integral=True):
            continue
        after_link += 1
        limits = []
        for row in rows:
            cap = 8
            for (_,size),used in zip(items,row):
                cap *= comb(size,used)
            limits.append(min(cap,n))
        conflicts = []
        for i,j in combinations(range(len(rows)),2):
            shared = [min(a,b) for a,b in zip(rows[i],rows[j])]
            if sum(shared) < 3 or sum(t*k for (t,_),k in zip(items,shared)) < 7:
                conflicts.append((i,j))
        if exact_marginals(n,rows,totals,integral=True,limits=limits,conflicts=conflicts):
            survivors.append(ts)
    require((after_low,after_link,len(survivors)) == (31,27,25), "corank 6 added checks")
    return tuple(survivors)


def all_covariance():
    tight5 = []
    profile_reports = []
    tagged_lp = Counter()
    for eta,p in ((0,2),(1,1),(2,0)):
        # On a tight rank budget the zero-deficit points are twins. The
        # p positive-deficit singleton lows can have mutual excess. For p=2,
        # e in 0..2 leaves deficit 3−e at each endpoint.
        for e in (range(3) if p == 2 else (0,)):
            total_deficit = 3*p-2*e
            r_min = 1
            r_max = eta+total_deficit
            geom = covariance_geometry(8,e)
            _,_,center_norm,dim = geom
            require(dim == 4 and (e or center_norm == Fraction(27,7)), (e,geom))
            for r in range(r_min,r_max+1):
                n = 40-eta-r
                trace = n*(7-center_norm)
                lower = trace-34*(dim-1)
                require(trace > 102 and 34*dim-trace == 34-lower,
                        ("trace complement", eta,p,r,e,trace))
                if e == 0:
                    require(trace == Fraction(22*n,7) and 136-trace == 34-lower, n)
                    require(Fraction(216-9*48+36*13,63) == 4, "corank 5 projector trace")
                options = defaultdict(set)
                for t,bits,d in product(range(9),product(range(2),repeat=p),range(r+1)):
                    s = sum(bits)
                    if not 0 <= t-s <= 8-p:
                        continue
                    a = 28-2*t+s-d
                    if not 0 <= a <= n:
                        continue
                    q,g,_ = col_geometry(8,p,e,t,bits,geom)
                    v = variance(n,a,g)
                    if 0 <= q <= 1 and lower*q <= v <= 34*q:
                        options[t].add(a)

                def exceptional_residues(ts):
                    # If all columns are multiples of three, the pair-excess
                    # total on each exceptional row is divisible by three.
                    # At most eta exceptions can be charged only to degree excess.
                    return any(t%3 for t in ts) or r <= eta+total_deficit//3

                candidates, surviving = check_patterns(n,8,216+2*e,options,exceptional_residues)
                key = (5,eta,p,e,r,n)
                refined, details, trials = refine_exceptions(eta,p,e,r,n,geom,lower,surviving)
                tagged_lp.update(trials)
                tight5.append((key,tuple(sorted(options)),trace,lower,len(candidates),
                               len(surviving),refined))
                for profile,exact_trace,ts in details:
                    profile_reports.append((key,profile,exact_trace,ts))
    print("Tight corank 5 (u,eta,p,mutual low excess,exceptions,F), allowed t, trace, lower, moments -> normal survivors -> final survivors:")
    for key,allowed,trace,lower,count,unrefined,ts in tight5:
        print(f"  {key}: {allowed}, trace={trace}, lower={lower}, {count} -> {unrefined} -> {len(ts)}")
    for (ts,profile,rows),count in sorted(tagged_lp.items()):
        print(f"  Corank 5 per-column LP: {ts}, profile={profile}, {rows} normal masks, {count} assignments.")
    eliminate_non_tight_five()

    geom = covariance_geometry(7,0)
    _,_,center_norm,dim = geom
    n = 40
    trace = n*(7-center_norm)
    lower = trace-34*(dim-1)
    require((center_norm,dim,trace,lower) == (Fraction(77,20),5,126,-10), "corank 6 geometry")
    require(Fraction(168-8*42+36*13,60) == dim, "corank 6 projector trace")
    options = {}
    for t in range(8):
        q,g,_ = col_geometry(7,0,0,t,(),geom)
        a = 28-2*t
        v = variance(40,a,g)
        require(a == 40*g and v == Fraction(a*(40-a),40), ("corank 6 center", t))
        if lower*q <= v <= 34*q:
            options[t] = {a}
    candidates, surviving = check_patterns(n,7,168,options,integral=True)
    print(f"Corank 6: t={tuple(options)}, trace={trace}, lower={lower}, "
          f"{len(candidates)} -> {len(surviving)} with integral grouped row counts.")
    surviving = corank_six_filters(surviving,options,n)
    print(f"Corank 6 after low marginals, normal restrictions and compatible row counts: {len(surviving)}.")
    return tight5, surviving, profile_reports


def column_signature(low_rows):
    return tuple(sorted(sum(((row >> c) & 1) << i for i, row in enumerate(low_rows))
                        for c in range(13)))


def low_matrices(ts, *, canonical=True):
    """Enumerate seven-row low supports, retaining only exact column signatures."""
    columns = range(13)
    eq_groups = tuple(range(i, i+ts.count(t)) for i,t in enumerate(ts)
                      if i == 0 or t != ts[i-1])
    pivot_col = eq_groups[-1].start
    kpiv = ts[pivot_col]
    require(ts == tuple(sorted(ts)) and kpiv >= 5, ("pivot group", ts))
    # A proposed row meets itself in six columns and the six other rows
    # in three. Its column-weight sum is 24.
    positions = combinations((c for c in columns if ts[c]),6)
    mandatory = {c for c in columns if ts[c] == 7}
    rows = [sum(1 << c for c in cols) for cols in positions
            if sum(ts[c] for c in cols) == 24 and mandatory.issubset(cols)]
    all_rows = (1 << len(rows))-1
    by_col = [sum(1 << i for i,row in enumerate(rows) if (row >> c)&1) for c in columns]
    pivot_rows = by_col[pivot_col] if canonical else all_rows
    others = all_rows ^ pivot_rows
    adjacent = [0]*len(rows)
    for i,j in combinations(range(len(rows)),2):
        common = rows[i]&rows[j]
        if common.bit_count() == 3 and sum(ts[c] for c in columns if (common >> c)&1) <= 22:
            adjacent[i] |= 1 << j
            adjacent[j] |= 1 << i

    @lru_cache(maxsize=None)
    def hits(common):
        return sum(1 << i for i,row in enumerate(rows) if row & common)

    found = {}

    def search(chosen, pool, remaining, left_pivot):
        left = 7-len(chosen)
        if left == 0:
            require(not any(remaining), ("column sums", ts, chosen))
            low_rows = tuple(rows[i] for i in chosen)
            require(all(a & b & c for a,b,c in combinations(low_rows,3)),
                    ("uncovered low triple", ts, low_rows))
            found.setdefault(column_signature(low_rows), low_rows)
            return
        if pool.bit_count() < left:
            return
        for c,count in enumerate(remaining):
            if not 0 <= count <= left:
                return
            if count == 0:
                pool &= all_rows ^ by_col[c]
            elif count == left:
                pool &= by_col[c]
        if (pool & pivot_rows).bit_count() < left_pivot or (pool & others).bit_count() < left-left_pivot:
            return
        group = pivot_rows if left_pivot else others
        options = pool & group
        while options:
            bit = options & -options
            options ^= bit
            i = bit.bit_length()-1
            # Remaining rows in this class have strictly larger indices.
            after = ((pool & (all_rows ^ group)) | options) & adjacent[i]
            for j in chosen:
                after &= hits(rows[j] & rows[i])
            next_counts = tuple(n-((rows[i] >> c)&1) for c,n in enumerate(remaining))
            search(chosen+(i,), after, next_counts, left_pivot-int(bool(left_pivot)))

    if not canonical:
        # All unordered seven-row sets, without pivot or within-group alignment.
        search((),all_rows,ts,7)
        return found
    for i,row in enumerate(rows):
        if not (pivot_rows >> i)&1:
            continue
        if any(tuple(c for c in group if (row >> c)&1) !=
               tuple(group[:sum((row >> c)&1 for c in group)]) for group in eq_groups):
            continue
        counts = tuple(n-((row >> c)&1) for c,n in enumerate(ts))
        # The root need not have the smallest index in its pivot class.
        search((i,),adjacent[i],counts,kpiv-1)
    return found


def row_orbit_representatives(signatures):
    """Relabel rows only when comparing the two enumeration modes."""
    representatives, seen = set(), set()
    for signature in sorted(signatures):
        if signature in seen:
            continue
        orbit = {tuple(sorted(sum(((col >> i)&1) << order[i] for i in range(7))
                              for col in signature)) for order in permutations(range(7))}
        seen.update(orbit)
        representatives.add(min(orbit))
    return representatives


def zero_columns_obstruction(ts, high, conflicts):
    zeros = tuple(c for c,t in enumerate(ts) if t == 0)
    require(len(zeros) == 2 and len(high) == 12, ("zero-column case", ts, high))
    zero_mask = sum(1 << c for c in zeros)
    positive = ((1 << 13)-1) ^ zero_mask
    by_tag = {tag: {h & positive: i for i,h in enumerate(high) if h & zero_mask == tag}
              for tag in (zero_mask,1 << zeros[0],1 << zeros[1])}
    require(all(len(group) == 4 for group in by_tag.values()), ("zero-column types", ts))
    full, left, right = by_tag.values()
    require(set(left) == set(right) == {positive ^ h for h in full}, ("complement groups", ts))
    complement_conflicts = {tuple(sorted((i,group[positive ^ h])))
                            for h,i in full.items() for group in (left,right)}
    require(len(complement_conflicts) == 8 and complement_conflicts == conflicts and
            all((high[i]&high[j]).bit_count() == 1 for i,j in complement_conflicts),
            ("complement conflicts", ts))
    require(all((high[i]&high[j]).bit_count() == 4 for i,j in combinations(full.values(),2)),
            ("both-zero overlap", ts))

    # The two zero columns have high total 28. No high has tag 00.
    n11 = 2*28-40
    n10 = n01 = 28-n11
    needed = [(n+7)//8 for n in (n11,n10,n01)]
    require((n11,n10,n01) == (16,12,12) and needed == [2,2,2] and
            needed[0]+max(needed[1:]) == len(full) and n11 == 8*needed[0],
            "complement packing")
    # Exactly two 11 fibres of size eight are forced. Their cross
    # intersection four consumes eight excess units per row, above two.
    require(8*(4-3) > 7*(28-8)-3*(54-8) == 2, "eight-point fibre budget")


def close_corank_six(patterns):
    """Close every remaining column pattern with exact incidence constraints."""
    counts = []
    for number,ts in enumerate(sorted(patterns),1):
        matrices = low_matrices(ts)
        counts.append(len(matrices))
        if number == 1:
            require(ts.count(max(ts)) > 1, "repeated maximum self-check")
            brute = low_matrices(ts,canonical=False)
            canonical_orbits = row_orbit_representatives(matrices)
            require(canonical_orbits == row_orbit_representatives(brute),
                    ("canonical enumeration misses a row orbit", ts))
            print(f"Repeated-maximum self-check #{number}: {len(brute)} unrestricted signatures, "
                  f"{len(matrices)} pivot signatures, {len(canonical_orbits)} equal row orbits.")
        totals = [(28-2*t,28-2*t) for t in ts]
        for low in matrices.values():
            common = tuple(a&b for a,b in combinations(low,2))
            high = tuple(h for h in seven_masks(ts,21) if
                         all((h&r).bit_count() == 3 for r in low) and all(h&pair for pair in common))
            rows = tuple(tuple((h >> c)&1 for c in range(13)) for h in high)
            if number <= 3:
                conflicts = {(i,j) for i,j in combinations(range(len(high)),2)
                             if (high[i]&high[j]).bit_count() < 3 or
                             any(not (r&high[i]&high[j]) for r in low)}
                zero_columns_obstruction(ts,high,conflicts)
                require(not exact_marginals(40,rows,totals,integral=True,
                                            limits=[8]*len(rows),conflicts=tuple(sorted(conflicts))),
                        ("unresolved integer marginals", number, low))
            else:
                caps = tuple((i,0,8) for i in range(len(rows)))
                require(marginal_solution(40,rows,totals,caps,force_certificate=True) is None,
                        ("unresolved rational marginals", number, low))
        print(f"Closed corank 6 multiset #{number}: {ts}, {len(matrices)} low matrices.")
    require(len(counts) == 25 and counts.count(0) == 8 and sum(counts[:3]) == 22 and
            sum(counts[3:]) == 243, ("low matrix counts", counts))
    print("Corank 6 closed: 25 multisets, 265 low matrices, 8 empty multisets.")
    print("Checked 243 exact rational Farkas vectors and 22 integer plus structural exclusions.")


def main():
    baseline()
    saturation()
    cases = rank_cases()
    small_coranks(cases)
    tight5, corank6, profiles5 = all_covariance()
    require(not profiles5 and all(not case[-1] for case in tight5), "unresolved corank 5 case")
    close_corank_six(corank6)
    print("Zero open branches. C(54,28,3) = 14.")


if __name__ == "__main__":
    main()
