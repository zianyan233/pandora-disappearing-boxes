"""Recompute the finite certificates in the paper with exact rational arithmetic."""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import combinations, groupby, permutations
from math import comb, factorial


@dataclass(frozen=True)
class Box:
    high: F
    prob: F
    cost: F = F(0)

    @property
    def cap(self):
        surplus = self.prob * self.high - self.cost
        if self.prob == 0 or surplus < 0:
            return surplus
        return surplus / self.prob

    def weight(self, t):
        return self.prob * max(0, self.cap - t)


def bernoulli(high, prob=1, cost=0):
    return Box(F(high), F(prob), F(cost))


class Search:
    """Unopened tuples are canonical type orders in the adaptive calculation,
    and surviving subwords in the list calculation. Held rewards are sorted.
    """
    def __init__(self, boxes, x):
        self.boxes = boxes
        self.x = x

    @cache
    def thin(self, word):
        if not word:
            return (((), F(1)),)
        result = defaultdict(F)
        for tail, mass in self.thin(word[1:]):
            result[tail] += (1 - self.x) * mass
            result[word[:1] + tail] += self.x * mass
        return tuple((out, w) for out, w in result.items() if w)

    @cache
    def continuation(self, rest, held, mode, fixed):
        held_law = self.thin(held) if mode == 'U' else ((held, F(1)),)
        return sum(pr * ph * self.value(next_word, next_held, mode, fixed)
                   for next_word, pr in self.thin(rest)
                   for next_held, ph in held_law)

    def outcomes(self, box, held, mode):
        for v, mass in ((0, 1 - box.prob), (box.high, box.prob)):
            if not mass:
                continue
            best = max(v, max(held, default=0))
            if mode == 'C':
                after = ()
            elif mode == 'R':
                after = (best,) if best else ()
            else:
                after = tuple(sorted(held + ((v,) if v else ())))
            yield mass, best, after

    def action(self, word, held, mode, fixed, index):
        box = self.boxes[word[index]]
        rest = word[:index] + word[index + 1:]
        # Stopping immediately precedes removal, also after the last opening.
        return -box.cost + sum(mass * max(best, self.continuation(rest, after, mode, fixed))
                               for mass, best, after in self.outcomes(box, held, mode))

    @cache
    def value(self, word, held, mode, fixed):
        best = max(held, default=F(0))
        for i, kind in enumerate(word):
            if fixed and i:
                break
            if not fixed and i and kind == word[i-1]:
                continue
            best = max(best, self.action(word, held, mode, fixed, i))
        return best

    def occupation_certificate(self, initial, mode):
        """Propagate unit flow down tight Bellman actions and check the primal objective."""
        levels = [defaultdict(F) for _ in range(len(initial) + 1)]
        levels[-1][initial, ()] = F(1)
        claim_mass = defaultdict(F)
        inspection_mass = defaultdict(F)
        for level in reversed(levels):
            for (word, held), reach in level.items():
                value = self.value(word, held, mode, False)
                now = max(held, default=0)
                if value == now:
                    claim_mass[now] += reach
                    continue
                choices = [self.action(word, held, mode, False, i) for i in range(len(word))]
                assert value == max(choices)
                index = choices.index(value)
                box = self.boxes[word[index]]
                rest = word[:index] + word[index+1:]
                inspection_mass[word[index]] += reach
                for mass, best, after in self.outcomes(box, held, mode):
                    flow = reach * mass
                    if best >= self.continuation(rest, after, mode, False):
                        claim_mass[best] += flow
                        continue
                    held_law = self.thin(after) if mode == 'U' else ((after, F(1)),)
                    for next_word, pr in self.thin(rest):
                        for next_held, ph in held_law:
                            levels[len(next_word)][next_word, next_held] += flow * pr * ph
        assert sum(claim_mass.values()) == 1
        reward = sum(v * reach for v, reach in claim_mass.items())
        cost = sum(self.boxes[kind].cost * reach for kind, reach in inspection_mass.items())
        assert reward - cost == self.value(initial, (), mode, False)
        return reward, cost

    def clear(self):
        self.value.cache_clear()
        self.continuation.cache_clear()
        self.thin.cache_clear()


def opening_probs(n, x):
    law = [F(1)]
    result = []
    for _ in range(n):
        nxt = [F(0)] * (len(law) + 1)
        opened = F(0)
        for count, mass in enumerate(law):
            yes = mass * x**count
            nxt[count] += mass - yes
            nxt[count+1] += yes
            opened += yes
        result.append(opened)
        law = nxt
    assert sum(law) == 1
    return result


def threshold_value(order, boxes, x, t):
    """Reach probabilities indexed by openings, without observing future lifetimes."""
    law = [F(1)]
    result = F(0)
    for kind in order:
        box = boxes[kind]
        assert box.cap > t
        nxt = [F(0)] * (len(law) + 1)
        for count, mass in enumerate(law):
            yes = mass * x**count
            result += yes * (box.prob * box.high - box.cost)
            nxt[count] += mass - yes
            nxt[count+1] += yes * (1 - box.prob)
        law = nxt
    return result


def benchmark(word, boxes, x):
    d = opening_probs(len(word), x)
    def W(t):
        weights = sorted((boxes[i].weight(t) for i in word), reverse=True)
        return sum(w * dk for w, dk in zip(weights, d))
    knots = {F(0)} | {b.cap for b in boxes if b.cap >= 0}
    for a, b in combinations(boxes, 2):
        if a.prob != b.prob:
            t = (a.prob*a.cap - b.prob*b.cap) / (a.prob - b.prob)
            if 0 < t < min(a.cap, b.cap):
                knots.add(t)
    knots = sorted(knots)
    tmin = min(knots, key=lambda t: t + W(t))
    pos = knots.index(tmin)
    dual = tmin + W(tmin)
    def slope(t):
        return (t + W(t) - dual) / (t - tmin)
    left = slope(knots[pos-1]) if pos else None
    right = slope(knots[pos+1]) if pos+1 < len(knots) else F(1)
    assert (left is None or left <= 0) and right >= 0
    root = F(0)
    if W(root):
        for lo, hi in zip(knots, knots[1:]):
            if W(hi) <= hi:
                root = lo + (hi-lo)*(W(lo)-lo)/(hi-lo+W(lo)-W(hi))
                break
    assert W(root) == root
    return root, dual, tmin, left, right


def count_optimum(boxes, word, x, mode):
    """Independent two-type recurrence. A top reward is collected immediately."""
    assert len(boxes) == 2
    top = max(b.high for b in boxes)
    low = min(b.high for b in boxes)

    @cache
    def binomial(n):
        return [(i, comb(n, i)*x**i*(1-x)**(n-i)) for i in range(n+1)]

    @cache
    def solve(a, b, held):
        claim = low if held else F(0)
        best = claim
        for i, size in enumerate((a, b)):
            if not size:
                continue
            box = boxes[i]
            action = -box.cost
            for v, mass in ((0, 1-box.prob), (box.high, box.prob)):
                if not mass:
                    continue
                if v == top:
                    action += mass*top
                    continue
                held_after = held + int(v > 0)
                if mode == 'C':
                    held_law = [(0, F(1))]
                elif mode == 'R':
                    held_law = [(int(held_after > 0), F(1))]
                else:
                    held_law = binomial(held_after)
                future = sum(pa*pb*ph*solve(na, nb, nh)
                             for na, pa in binomial(a-int(i == 0))
                             for nb, pb in binomial(b-int(i == 1))
                             for nh, ph in held_law if pa*pb*ph)
                action += mass * max(claim, v, future)
            best = max(best, action)
        return best

    return solve(word.count(0), word.count(1), 0)


def letters(word):
    return ''.join(chr(65 + t) for t in word)


def small_instance(name, boxes, word, x):
    search = Search(boxes, x)
    root, dual, tmin, left, right = benchmark(word, boxes, x)
    eligible = tuple(i for i in word if boxes[i].cap > root)
    priority = tuple(sorted(eligible, key=lambda i: (-boxes[i].weight(root), i)))
    alg = threshold_value(priority, boxes, x, root)
    orders = sorted(set(permutations(word)))
    blocks = [order for order in orders if len(list(groupby(order))) == len(set(word))]
    print(f'[{name}] x={x}, boxes={letters(word)}')
    for j, b in enumerate(boxes):
        print(f'  {letters((j,))}: high={b.high}, p={b.prob}, cost={b.cost}')
    print(f'  Lagrangian={dual}, minimizer={tmin}, slopes={left},{right}')
    print(f'  t*={root}, ALG={alg}, eligible order={letters(priority)}')
    rows = {}
    for mode in ('R', 'U', 'C'):
        opt = search.value(word, (), mode, False)
        assert opt == count_optimum(boxes, word, x, mode)
        values = {order: search.value(order, (), mode, True) for order in orders}
        best = max(values.values())
        best_block = max(values[o] for o in blocks)
        ordered = next(o for o in orders if values[o] == best)
        blocked = next(o for o in blocks if values[o] == best_block)
        actions = [search.action(word, (), mode, False, word.index(k)) for k in sorted(set(word))]
        assert dual >= opt >= best >= best_block >= alg >= root >= dual/2
        print(f'  {mode}: OPT={opt}, list={best} ({letters(ordered)}), '
              f'block={best_block} ({letters(blocked)}), first-open={",".join(map(str, actions))}')
        reward, cost = search.occupation_certificate(word, mode)
        print(f'     optimal flow: expected reward={reward}, expected cost={cost}, terminal mass=1')
        rows[mode] = (opt, best, best_block, alg, dual)
    search.clear()
    return rows


def finite_certificates(k):
    # Exact parameter subsequence of Example 14 at x=1/2, with one extra sure box.
    T = 2**k
    n, b, m = 2**T - 1, 2**T // T**2, 2**T // T**4
    h, p, c = T, F(1, T**2), 1 + F(1, T)
    d = T - 6*k
    assert d > 0 and m == (b + T*T - 1) // (T*T)
    assert b == (n + T*T - 1) // (T*T)
    assert m * F(1, 2)**d == T*T
    rare_gain = p*h
    assert c-1 > p*(h-1)
    single_bound = c + 2*rare_gain
    reservation_bound = 1 + c * (b+1) * F(T, n)
    upper = max(single_bound, reservation_bound)
    assert upper == 1 + F(3, T)
    fewer_than_d = F(1, (T-1)**2)
    assert F(T*T, (T*T-d)**2) <= fewer_than_d
    absent_fallback = F(2, T*T)
    assert F(1+m, b+1) <= absent_fallback
    hit = (1-fewer_than_d)*(d*p-comb(d, 2)*p*p)
    lower = 1 + (h-1)*hit - absent_fallback
    print(f'[Conjecture 21] T={T}, n={n}, B={b}, split prefix={m}, d={d}')
    print(f'  candidate upper={upper}, split-list lower={lower}, ratio upper={upper/lower}')
    assert upper/lower < F(5, 8)
    exp_prefix = sum(F(1, factorial(i)) for i in range(5))
    assert F(5, 8) == 1 - 1/F(8, 3) < 1 - 1/exp_prefix
    # Identical eligibility and net utility per inspection for J = 2T.
    for prob, height in ((p, h), (F(1), F(1)), (F(1), c)):
        lifted = bernoulli(2*T, prob, prob*(2*T-height))
        assert lifted.cost > 0 and lifted.cap == height
        assert prob*lifted.high - lifted.cost == prob*height

    # A single high-cost sure box alongside the same long shots.
    d = T-2*k
    mu = F(n, 2**d)
    assert T*T-1 <= mu <= T*T
    fail = F(T*T, (T*T-1-T)**2)
    assert mu/(mu-d)**2 <= fail
    count_lower = d*(1-fail)
    dual_lower = 1 + p*(h-1)*(count_lower-1)
    opt_upper = 1 + 2*rare_gain
    print(f'[Recall and the Lagrangian] T={T}, d={d}, E_n lower={count_lower}')
    print(f'  R,U optimum upper={opt_upper}, dual lower={dual_lower}, ratio upper={opt_upper/dual_lower}')
    assert opt_upper/dual_lower < F(5, 8)


def fixed_list_limit_certificate():
    # Directed rational bounds on the logarithm and exponential in the limit.
    a, b = F(513, 1000), F(1541, 1000)
    y = (b-a)/(b+a)
    log_lower = 2*sum(y**(2*j+1)/(2*j+1) for j in range(16))
    log_upper = log_lower + 2*y**33/(33*(1-y*y))
    assert 0 < a*log_lower < a*log_upper < 1
    exp_upper = 1 / sum((1/a)**j/factorial(j) for j in range(19))
    list_upper = 1 - a/b + (1-a*log_lower)/b
    adaptive_lower = (1-a/b)*(1-exp_upper) + 1/b
    ratio = list_upper/adaptive_lower
    digits = 10**7
    up = F(-(-ratio.numerator*digits // ratio.denominator), digits)
    assert up < F(389, 500)
    print(f'[Two-type fixed lists, R] a={a}, b={b}, limit superior <= {up} < 389/500')


if __name__ == '__main__':
    finite_certificates(7)
    fixed_list_limit_certificate()
    sample = small_instance('Four-box hierarchy',
                            [bernoulli(8, '1/4', '1/4'), bernoulli(4, '3/4')],
                            (0, 0, 1, 1), F(1, 2))
    for mode in ('R', 'U'):
        opt, best, block, alg, dual = sample[mode]
        assert dual > opt > best > block > alg
    word = (0, 1, 1, 1, 1)
    free = small_instance('Free sure box', [bernoulli(1), bernoulli(4, '1/16')],
                          word, F(1, 2))
    costly = small_instance('Equal high rewards, both costs positive',
                            [bernoulli(8, 1, 7), bernoulli(8, '1/16', '1/4')],
                            word, F(1, 2))
    assert free['R'][0] > costly['R'][0] == costly['U'][0] == costly['C'][0]
    assert free['R'][4] == costly['R'][4]
