import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

set_option autoImplicit false

/-! Exact certificates for the finite instances in the accompanying paper. -/
namespace Pandora

theorem finiteRatio :
    (131/128 : ℚ) / (221691143/133169152) = 136290304/221691143 ∧
    (136290304/221691143 : ℚ) < 5/8 := by norm_num

theorem rationalEndpoint : (5/8 : ℚ) = 1 - 1/(8/3) := by norm_num

theorem exponentialComparison : (5/8 : ℝ) < 1 - 1/Real.exp 1 := by
  have h : (8/3 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h' : (1 : ℝ) / Real.exp 1 < 3/8 := (div_lt_iff₀ (Real.exp_pos 1)).2 (by linarith)
  linarith


theorem finiteSplit :
    (1 + 127 * (1 - 1/(127:ℚ)^2) *
      (86/128^2 - 3655/(128:ℚ)^4) - 2/128^2) = 221691143/133169152 ∧
    (1 + (129/128 : ℚ) * (2^114 + 1) * 128 / (2^128 - 1)) ≤ 131/128 := by norm_num

/-- The singleton beats both weights on the whole closed interval. -/
theorem surplusGap (s L t : ℝ) (hs : 0 < s) (hs₁ : s < 1) (hL : 1 < L)
    (ht : t ≤ 1) :
    (s/L) * (1/s-t) < 1+1/L-t ∧ 1-t < 1+1/L-t := by
  have h : 0 < (L-s)*(1-t)+s :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) hs
  constructor
  · field_simp [ne_of_gt hs, ne_of_gt (show 0 < L by linarith)]
    nlinarith [mul_pos hs h]
  · linarith [one_div_pos.mpr (show 0 < L by linarith)]

theorem exampleCrossing (p H : ℝ) (hp : 0 < p) (hp₁ : p < 1)
    (hH : 1 < H) (hmean : p*H < 1) :
    let tc := (1-p*H)/(1-p)
    0 < tc ∧ tc < 1 ∧ 1-tc = p*(H-tc) := by
  dsimp
  have hd : 0 < 1-p := by linarith
  refine ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by nlinarith), ?_⟩
  field_simp [ne_of_gt hd]
  ring

theorem finiteBenchmark :
    (1 + (127/128^2 : ℚ) * (30119785074/264225025 - 1)) =
      8120718935823/4329062809600 ∧
    (65/64 : ℚ) / (8120718935823/4329062809600) = 338208032000/624670687371 ∧
    (338208032000/624670687371 : ℚ) < 5/8 := by norm_num

def wA (t : ℚ) := (7-t)/4
def wB (t : ℚ) := 3*(4-t)/4
def firstPair : ℚ := 1+1/2
def lastPair : ℚ := 3/8+19/64
def root : ℚ := 1453/587

theorem crossing :
    wA (5/2) = wB (5/2) ∧ root < 5/2 ∧ wA root < wB root ∧
    firstPair * wB root + lastPair * wA root = root ∧
    5/2 + (firstPair+lastPair)*wA (5/2) = 2531/512 ∧
    1-firstPair*(3/4)-lastPair/4 = -75/256 ∧
    1-firstPair/4-lastPair*(3/4) = 31/256 := by
  norm_num [wA, wB, root, firstPair, lastPair]

/-! The four-box LP. A state counts unopened A, unopened B, and held rewards
of 4. A reward of 8 can be claimed immediately. Each row gives a dual
potential and the primal probability of reaching the pre-inspection state. -/
structure State where
  a : Nat
  b : Nat
  h : Nat
  deriving DecidableEq, Repr

structure Row where
  st : State
  val : ℚ
  mass : ℚ

def row (a b h : Nat) (v m : ℚ) : Row := ⟨⟨a,b,h⟩,v,m⟩

def rRows : List Row := [
  row 2 2 0 (2095/512) 1, row 2 1 0 (123/32) (1/32),
  row 2 1 1 (161/32) (3/32), row 1 2 0 (243/64) 0,
  row 2 0 0 (77/32) (17/512), row 2 0 1 (161/32) (51/512),
  row 1 1 0 (7/2) (1/16), row 1 1 1 (19/4) (105/512),
  row 0 2 0 (27/8) 0, row 1 0 0 (7/4) (355/4096),
  row 1 0 1 (19/4) (1137/4096), row 0 1 0 3 (1/32),
  row 0 1 1 4 (57/512), row 0 0 0 0 (219/4096),
  row 0 0 1 4 (729/4096)]

def uRows : List Row := [
  row 2 2 0 (15259/4096) 1, row 2 1 0 (1725/512) 0,
  row 2 1 1 (19/4) 0, row 1 2 0 (449/128) (3/32),
  row 2 0 0 (77/32) 0, row 2 0 1 (19/4) 0, row 2 0 2 (19/4) 0,
  row 1 1 0 (103/32) (3/16), row 1 1 1 (19/4) 0,
  row 0 2 0 (27/8) (57/512), row 1 0 0 (7/4) (15/128),
  row 1 0 1 (19/4) 0, row 1 0 2 (19/4) 0, row 0 1 0 3 (969/4096),
  row 0 1 1 4 0, row 0 0 0 0 (609/4096), row 0 0 1 4 0, row 0 0 2 4 0]

abbrev Law (α : Type) := List (ℚ × α)

def expect {α : Type} (law : Law α) (f : α → ℚ) : ℚ :=
  (law.map fun (p,z) => p * f z).sum

def binomialHalf (n : Nat) : Law Nat :=
  (List.range (n+1)).map fun k => ((n.choose k : ℚ)/2^n,k)

inductive Destination
  | next (s : State)
  | halt (reward : ℚ)
  deriving DecidableEq

open Destination

def potential (rows : List Row) (s : State) : ℚ :=
  ((rows.find? fun entry => entry.st == s).map Row.val).getD 0

def returnAt (rows : List Row) : Destination → ℚ
  | next s => potential rows s
  | halt reward => reward

/-- Transition after choosing to continue. In R one presence bit suffices. -/
def removal (permanent : Bool) (s : State) : List (ℚ × Destination) := do
  let (pa,a) ← binomialHalf s.a
  let (pb,b) ← binomialHalf s.b
  let (ph,h) ← if permanent then [(1,min s.h 1)] else binomialHalf s.h
  return (pa*pb*ph,next ⟨a,b,h⟩)

def claim (h : Nat) : ℚ := if h = 0 then 0 else 4

def post (rows : List Row) (permanent : Bool) (s : State) : Law Destination :=
  let law := removal permanent s
  if claim s.h ≥ expect law (returnAt rows) then [(1,halt (claim s.h))] else law

def mix (p : ℚ) (hit miss : Law Destination) : Law Destination :=
  hit.map (fun (w,z) => (p*w,z)) ++ miss.map (fun (w,z) => ((1-p)*w,z))

structure Action where
  cost : ℚ
  law : Law Destination

def payoff (rows : List Row) (a : Action) : ℚ := expect a.law (returnAt rows) - a.cost

def choices (rs : List Row) (permanent : Bool) (s : State) : List Action :=
  let ifA : State := {s with a := s.a-1}
  let ifB : State := {s with b := s.b-1}
  let a : Action := ⟨1/4, mix (1/4) [(1,halt 8)] (post rs permanent ifA)⟩
  let b : Action := ⟨0, mix (3/4) (post rs permanent {ifB with h := s.h+1})
    (post rs permanent ifB)⟩
  (if s.a > 0 then [a] else []) ++ (if s.b > 0 then [b] else [])

def optimal (rs : List Row) (permanent : Bool) (s : State) : Action :=
  (choices rs permanent s).foldl (fun old a => if payoff rs old < payoff rs a then a else old)
    ⟨0, [(1,halt (claim s.h))]⟩

def initial : State := ⟨2,2,0⟩

/-- Each Bellman maximum is attained. Every continuation, even for an
unchosen action, refers to a state in the table (closure under raw removal
is also checked by the finite state domain). -/
def domain (permanent : Bool) : List State := do
  let a ← List.range 3
  let b ← List.range 3
  let h ← List.range ((if permanent then min (2-b) 1 else 2-b)+1)
  return ⟨a,b,h⟩

def checkDual (rs : List Row) (permanent : Bool) : Bool :=
  (rs.map Row.st).length == (domain permanent).length &&
  (domain permanent).all (fun s => (rs.map Row.st).contains s) &&
  rs.all (fun r => r.val == payoff rs (optimal rs permanent r.st))

/-- Expand all tight-action state flows into edge flows. Post-inspection
stopping ties and pre-inspection ties are resolved as in the Python verifier. -/
def edges (rs : List Row) (permanent : Bool) : Law Destination :=
  rs.flatMap fun r =>
    (optimal rs permanent r.st).law.map fun (p,z) => (r.mass*p,z)

def incoming (flows : Law Destination) (z : Destination) : ℚ :=
  ((flows.filter fun edge => edge.2 == z).map Prod.fst).sum

def checkFlow (rs : List Row) (permanent : Bool) : Bool :=
  let flows := edges rs permanent
  rs.all fun r => decide (0 ≤ r.mass) &&
    r.mass == (if r.st == initial then 1 else 0) + incoming flows (next r.st)

def totalCost (rs : List Row) (permanent : Bool) : ℚ :=
  (rs.map fun r => r.mass * (optimal rs permanent r.st).cost).sum

theorem dualR : checkDual rRows true = true := by decide +kernel
theorem dualU : checkDual uRows false = true := by decide +kernel
theorem flowR : checkFlow rRows true = true := by decide +kernel
theorem flowU : checkFlow uRows false = true := by decide +kernel

def totals (rs : List Row) (permanent : Bool) : ℚ × ℚ × ℚ :=
  let f := edges rs permanent
  let m₄ := incoming f (halt 4)
  let m₈ := incoming f (halt 8)
  (incoming f (halt 0) + m₄ + m₈, 4*m₄+8*m₈, totalCost rs permanent)

theorem totalsR : totals rRows true = (1,17575/4096,815/4096) := by decide +kernel
theorem totalsU : totals uRows false = (1,16499/4096,155/512) := by decide +kernel

theorem rootActions :
    ((choices rRows true initial).map (payoff rRows)) = [7793/2048,2095/512] ∧
    ((choices uRows false initial).map (payoff uRows)) = [15259/4096,58733/16384] := by
  decide +kernel

theorem objectives :
    (17575/4096-815/4096 : ℚ) = 2095/512 ∧
    (16499/4096-155/512 : ℚ) = 15259/4096 := by norm_num

/-! Evaluate the six complete words independently of the supplied LP rows.
The list of subwords retains multiplicities: every labeled survival mask is
equally likely. Fuel four suffices since each inspection shortens the word. -/
inductive Kind
  | A | B
  deriving DecidableEq

open Kind

def masks : List Kind → List (List Kind)
  | [] => [[]]
  | k :: ks => let tails := masks ks; tails ++ tails.map (k :: ·)

def afterFailure (future : List Kind → ℚ) (ks : List Kind) : ℚ :=
  ((masks ks).map future).sum / 2^ks.length

def listValue (permanent : Bool) : Nat → List Kind → Nat → ℚ
  | 0, _, h => claim h
  | _+1, [], h => claim h
  | fuel+1, k::ks, h =>
    let postValue := fun held =>
      let future := fun word =>
        if permanent then listValue permanent fuel word (min held 1)
        else expect (binomialHalf held) (listValue permanent fuel word)
      max (claim held) (afterFailure future ks)
    let inspect := match k with
      | A => -1/4 + 8/4 + (3/4)*postValue h
      | B => (3/4)*postValue (h+1) + (1/4)*postValue h
    max (claim h) inspect

def words : List (List Kind) :=
  [[A,A,B,B],[A,B,A,B],[A,B,B,A],[B,A,A,B],[B,A,B,A],[B,B,A,A]]

def scaledListValues (permanent : Bool) : List ℚ :=
  words.map fun word => 16384 * listValue permanent 4 word 0

theorem fixedListsR : scaledListValues true =
    [59980,61324,62236,66060,65756,65276] := by decide +kernel
theorem fixedListsU : scaledListValues false =
    [59980,60460,61021,58284,58493,58733] := by decide +kernel

/-- The balancing threshold accepts precisely the first positive reward. -/
def firstSuccess : Nat → List Kind → ℚ
  | 0, _ | _+1, [] => 0
  | fuel+1, k::ks =>
    let cont := afterFailure (firstSuccess fuel) ks
    match k with
    | A => -1/4 + 8/4 + (3/4)*cont
    | B => 3 + (1/4)*cont

theorem thresholdValue : firstSuccess 4 [B,B,A,A] = 58733/16384 := by decide +kernel

theorem hierarchyR :
    (2531/512 : ℚ) > 2095/512 ∧ (2095/512 : ℚ) > 16515/4096 ∧
    (16515/4096 : ℚ) > 16319/4096 ∧ (16319/4096 : ℚ) > 58733/16384 := by norm_num

theorem hierarchyU :
    (2531/512 : ℚ) > 15259/4096 ∧ (15259/4096 : ℚ) > 61021/16384 ∧
    (61021/16384 : ℚ) > 14995/4096 ∧ (14995/4096 : ℚ) > 58733/16384 := by norm_num

#print axioms finiteRatio
#print axioms rationalEndpoint
#print axioms exponentialComparison
#print axioms finiteSplit
#print axioms surplusGap
#print axioms exampleCrossing
#print axioms finiteBenchmark
#print axioms crossing
#print axioms dualR
#print axioms dualU
#print axioms flowR
#print axioms flowU
#print axioms totalsR
#print axioms totalsU
#print axioms rootActions
#print axioms objectives
#print axioms fixedListsR
#print axioms fixedListsU
#print axioms thresholdValue
#print axioms hierarchyR
#print axioms hierarchyU
end Pandora
