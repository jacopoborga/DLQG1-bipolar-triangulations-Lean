/-
Copyright (c) 2026 DirectedDistances contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Order.Cadlag

/-!
# Busemann functions for directed distances in the UIBOT

Theorems 1.4, 1.6, 1.7 and 1.8 of Borga and Gwynne, *Directed distances in bipolar-oriented
triangulations: exact exponents and scaling limits*, arXiv:2510.26123v2. The other `sorry`s are
facts showing that the definitions make sense. All of them are proved in the Solution.

The uniform infinite bipolar-oriented triangulation (UIBOT) `M_{-∞,∞}` is built from a two-sided
random walk by the KMSW procedure (Definition 3.3 and Remark 3.4), and `M_{0,∞}` is cut out of it
along two extremal paths (Definition 1.3). A dart is an edge with one of its two ends. LDP and SDP
are the longest and shortest directed path lengths of Definition 1.2.
-/

@[expose] public noncomputable section
/-! ## The KMSW procedure -/
namespace DirectedDistances
open Quiver MeasureTheory
/-- `SDP(a,b)` in a directed graph: the least length of a directed path, `∞` if there is none. -/
def sdp.{u, v} {V : Type u} [Quiver.{v} V] (a b : V) : ℕ∞ := ⨅ p : Path a b, (p.length : ℕ∞)
/-- The walk increment coded by `c`: 0 is `(-1,0)`, 1 is `(0,1)` and 2 is `(1,-1)`. -/
def RandomWalk.lazyTwoDimensionalStep (c : Fin 3) : ℤ × ℤ :=
  ((c : ℤ) - 1, if c = 0 then 0 else if c = 1 then 1 else -1)
/-- The uniform law on the three increment codes. -/
def RandomWalk.uniformCodeMeasure : Measure (Fin 3) := Measure.uniformOfFinset Finset.univ
/-- Inserts `x` just after `a` in the cyclic order `σ`. -/
def PlanarMap.insertAfter.{u} {D : Type u} [DecidableEq D] (σ : Equiv.Perm D) (a x : D) :
    Equiv.Perm D := σ * Equiv.swap a x
/-- Inserts `x` just before `a` in the cyclic order `σ`. -/
def PlanarMap.insertBefore.{u} {D : Type u} [DecidableEq D] (σ : Equiv.Perm D) (a x : D) :
    Equiv.Perm D := Equiv.swap a x * σ
end DirectedDistances
namespace DirectedDistances.KMSW
open Quiver DirectedDistances.PlanarMap
/-- The three increments of a KMSW walk: `down` is `(1,-1)`, `left` is `(-1,0)`, `up` is `(0,1)`. -/
inductive Step | down | left | up
  deriving DecidableEq
/-- A map `m_n` of the KMSW procedure (Definition 3.3), with numbered vertices and edges.
`nextVertex`, `nextEdge`: how many there are; `west`, `east`: the ends of an edge; `present`: false
for missing edges; `triangles`: old active, new active and third edge of each triangle; `active`:
the active edge `λ_n`; `UL`, `UR`, `LL`, `LR`: the upper-left, upper-right, lower-left and
lower-right boundaries (Definition 3.2), from west to east. -/
structure State where
  (nextVertex nextEdge : ℕ)
  (west east : ℕ → ℕ)
  present : ℕ → Bool
  triangles : List (ℕ × ℕ × ℕ)
  active : ℕ
  (UL UR LL LR : List ℕ)
/-- The initial map `m_0`: a single edge `λ_0` (edge 0) directed from vertex 0 to vertex 1. -/
def kmswInit : State where
  nextVertex := 2; nextEdge := 1; west := fun _ => 0; east := fun _ => 1; present := fun _ => true
  triangles := []; active := 0; UL := [0]; UR := []; LL := []; LR := [0]
/-- Adds an edge with west end `a` and east end `b`; it is a missing edge if `p` is false. -/
def State.addEdge (s : State) (a b : ℕ) (p : Bool) : State :=
  { s with nextEdge := s.nextEdge + 1
           west := fun e => if e = s.nextEdge then a else s.west e
           east := fun e => if e = s.nextEdge then b else s.east e
           present := fun e => if e = s.nextEdge then p else s.present e }
/-- The number of codes, 3, is not 0. -/
theorem kmswCodeStep._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) ((2 : ℕ) + 1) := by sorry
attribute [local instance 1000000] kmswCodeStep._proof_1 in
/-- The increment coded by `c`: 0 is left, 1 is up and 2 is down. -/
def kmswCodeStep (c : Fin 3) : Step := if c = 0 then .left else if c = 1 then .up else .down
/-- One step of the KMSW procedure (Definition 3.3). A down step makes the first upper-right missing
edge active, or adds a new active edge at the end of the old one. Left and up steps add a triangle
with a new active edge; its third edge is new and missing, except in a left step that can use the
next upper-left edge. -/
def kmswStepOfStep (s : State) : Step → State
  | .down => match s.UR with
    | e :: es => { s with active := e, UL := s.UL ++ [e], UR := es
                          present := fun f => if f = e then true else s.present f }
    | [] =>
      let t := s.addEdge (s.east s.active) s.nextVertex true
      { t with nextVertex := s.nextVertex + 1, active := s.nextEdge
               UL := s.UL ++ [s.nextEdge], LR := s.LR ++ [s.nextEdge] }
  | .left => match s.UL.dropLast.reverse with
    | e :: es =>
      let t := s.addEdge (s.west e) (s.east s.active) true
      { t with active := s.nextEdge, UL := es.reverse ++ [s.nextEdge]
               triangles := s.triangles ++ [(s.active, s.nextEdge, e)] }
    | [] =>
      let t := s.addEdge s.nextVertex (s.east s.active) true
      let u := t.addEdge s.nextVertex (s.west s.active) false
      { u with nextVertex := s.nextVertex + 1, active := s.nextEdge
               UL := [s.nextEdge], LL := (s.nextEdge + 1) :: s.LL
               triangles := s.triangles ++ [(s.active, s.nextEdge, s.nextEdge + 1)] }
  | .up =>
    let t := s.addEdge (s.west s.active) s.nextVertex true
    let u := t.addEdge s.nextVertex (s.east s.active) false
    { u with nextVertex := s.nextVertex + 1, active := s.nextEdge
             UL := s.UL.dropLast ++ [s.nextEdge], UR := (s.nextEdge + 1) :: s.UR
             triangles := s.triangles ++ [(s.active, s.nextEdge, s.nextEdge + 1)] }
/-- One KMSW step, with the increment given by its code `c`. -/
def kmswStep (s : State) (c : Fin 3) : State := kmswStepOfStep s (kmswCodeStep c)
/-- The map `m_n` built by the first `n` KMSW steps of the walk with increment codes `w`. -/
def kmswStage (w : ℕ → Fin 3) : ℕ → State
  | 0 => kmswInit
  | n + 1 => kmswStep (kmswStage w n) (w n)
/-- The first coordinate `L(n)` of the walk with increment codes `w`, started from 0. -/
def L (w : ℕ → Fin 3) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (RandomWalk.lazyTwoDimensionalStep (w i)).1
/-- The second coordinate `R(n)` of the walk with increment codes `w`, started from 0. -/
def R (w : ℕ → Fin 3) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (RandomWalk.lazyTwoDimensionalStep (w i)).2
open scoped Classical
/-- The active edge `λ_m` of the map `m_m`. -/
def act (w : ℕ → Fin 3) (m : ℕ) : ℕ := (kmswStage w m).active
/-- The active edge is one of the edges of the map, at this and all later steps. -/
theorem act_lt_nextEdge (w : ℕ → Fin 3) {m n : ℕ} (hmn : m ≤ n) :
    act w m < (kmswStage w n).nextEdge := by sorry
/-- The west end of edge `e` (its initial vertex, if not missing), read off the map `m_e`. -/
def edgeWest (w : ℕ → Fin 3) (e : ℕ) : ℕ := (kmswStage w e).west e
/-- The east end of edge `e` (its terminal vertex, if not missing), read off the map `m_e`. -/
def edgeEast (w : ℕ → Fin 3) (e : ℕ) : ℕ := (kmswStage w e).east e
/-- The initial vertex of the active edge `λ_n`. -/
def activeInitial (w : ℕ → Fin 3) (n : ℕ) : ℕ := edgeWest w (act w n)
/-- The vertices of the infinite map built by `w`, given by their number `id`. -/
structure PresentVertex (w : ℕ → Fin 3) where
  id : ℕ
  deriving DecidableEq
/-- Edge `e` is a non-missing edge of the infinite map built by `w`: it is one in some `m_n`. -/
def EdgePresent (w : ℕ → Fin 3) (e : ℕ) : Prop :=
  ∃ n, e < (kmswStage w n).nextEdge ∧ (kmswStage w n).present e = true
/-- The directed graph of that map: one arrow, from west to east end, for each non-missing edge. -/
instance presentVertexQuiver (w : ℕ → Fin 3) : Quiver (PresentVertex w) where
  Hom u v := {e : ℕ // EdgePresent w e ∧ edgeWest w e = u.id ∧ edgeEast w e = v.id}
/-- `LDP(x,z)` in the infinite map built by `w`: the supremum of the lengths of directed paths from
`x` to `z`, with `-∞` (`⊥`) if there is none and `∞` if the lengths are unbounded. -/
def presentLdp {w : ℕ → Fin 3} (x z : PresentVertex w) : WithBot ℕ∞ :=
  ⨆ p : Path x z, ((p.length : ℕ∞) : WithBot ℕ∞)
/-- The last edge added by step `m`: a lower-left missing edge if `L` has a new minimum at `m`. -/
def kmswLLCreatedEdge (w : ℕ → Fin 3) (m : ℕ) : ℕ := (kmswStage w m).nextEdge - 1
/-- The walk reaches every level that marks a boundary vertex: `R` hits `-k` for all `k ≥ 1`, and
`L` hits `k` for all `k ≤ -1`. This holds almost surely. -/
structure BoundaryHitWitnesses (w : ℕ → Fin 3) : Prop where
  rightHit : ∀ k : ℤ, 1 ≤ k → ∃ n, R w n = -k
  leftHit : ∀ k : ℤ, k ≤ -1 → ∃ n, L w n = k
/-- A positive integer is at least 1. -/
theorem boundaryHitTime._proof_2 (k : ℤ) (hk : 0 < k) : 1 ≤ k := by sorry
/-- An integer that is neither 0 nor positive is at most `-1`. -/
theorem boundaryHitTime._proof_4 (k : ℤ) (hk0 : ¬ k = 0) (hk : ¬ 0 < k) : k ≤ -1 := by sorry
/-- For `k ≥ 1` there is a time when `R = -k`. -/
theorem boundaryHitTime._proof_5 (w : ℕ → Fin 3) (h : BoundaryHitWitnesses w) (k : ℤ)
    (hk : 0 < k) : ∃ n, R w n = -k := h.rightHit k (boundaryHitTime._proof_2 k hk)
/-- For `k ≤ -1` there is a time when `L = k`. -/
theorem boundaryHitTime._proof_6 (w : ℕ → Fin 3) (h : BoundaryHitWitnesses w) (k : ℤ)
    (h0 : ¬ k = 0) (hk : ¬ 0 < k) : ∃ n, L w n = k := h.leftHit k (boundaryHitTime._proof_4 k h0 hk)
/-- The time `τ_k` when `x_k` is first the initial vertex of the active edge: 0 for `k = 0`, the
first time `R = -k` for `k ≥ 1`, and the first time `L = k` for `k ≤ -1`. -/
def boundaryHitTime (w : ℕ → Fin 3) (h : BoundaryHitWitnesses w) (k : ℤ) : ℕ := by
  classical exact if hk0 : k = 0 then 0
    else if hk : 0 < k then Nat.find (boundaryHitTime._proof_5 w h k hk)
    else Nat.find (boundaryHitTime._proof_6 w h k hk0 hk)
/-- The boundary vertex `x_k` of `M_{0,∞}`, numbered from west to east with `λ_0 = (x_0,x_1)`. For
other `k` it is the initial vertex of the active edge at time `τ_k`. -/
def boundaryVertex (w : ℕ → Fin 3) (h : BoundaryHitWitnesses w) (k : ℤ) : ℕ := by
  classical exact if hk0 : k = 0 then 0 else if hk1 : k = 1 then 1
    else activeInitial w (boundaryHitTime w h k)
/-- The boundary vertex `x_k`, as a vertex of the directed graph of the map. -/
def boundaryPresentVertex (w : ℕ → Fin 3) (h : BoundaryHitWitnesses w) (k : ℤ) :
    PresentVertex w := ⟨boundaryVertex w h k⟩
/-- The `i`-th element, counted from 0, of the set where `P` holds (0 if there is none). -/
def natSelect (P : ℕ → Prop) [DecidablePred P] (i : ℕ) : ℕ :=
  if h : ∃ m, i < Nat.count P (m + 1) then Nat.find h else 0
/-- The `i`-th edge, counted from 0, of the lower-right boundary of `M_{0,∞}`: the active edge at
the `i`-th time when `R` is below all its earlier values. Edge 0 is `λ_0`. -/
def kmswRightBoundaryEdge (w : ℕ → Fin 3) (i : ℕ) : ℕ :=
  act w (natSelect (fun m => ∀ j, j < m → R w m < R w j) i)
/-- The root edge `λ_0 = (x_0,x_1)` of `M_{0,∞}`, as a dart at `x_0`. -/
def futureMapRootDart : ℕ × Bool := (0, false)
/-! ### Rotations: the counterclockwise order of darts around each vertex -/
/-- The darts of a map with `k` edges: an edge with an end, false for west and true for east. -/
abbrev StageDart (k : ℕ) := Fin k × Bool
/-- The vertex at which a dart is based. -/
def stageEndpoint (s : State) (d : StageDart s.nextEdge) : ℕ :=
  if d.2 then s.east d.1.val else s.west d.1.val
namespace StageRotation
variable (k r : ℕ)
/-- Old edge `e` has a number below `k + r`. -/
theorem allocation._proof_4 (e : Fin k) : e.val < k + r := by sorry
/-- New edge `e` gets a number below `k + r`. -/
theorem allocation._proof_6 (e : Fin r) : k + e.val < k + r := by sorry
/-- An edge with a number `k` or more is a new one. -/
theorem allocation._proof_8 (d : StageDart (k + r)) (h : ¬ d.1.val < k) :
    d.1.val - k < r := by sorry
/-- Case distinction between old and new darts. -/
abbrev allocation.match_1.{u_1} (motive : StageDart k ⊕ StageDart r → Sort u_1)
    (x : StageDart k ⊕ StageDart r) (h_1 : ∀ e b, motive (.inl (e, b)))
    (h_2 : ∀ e b, motive (.inr (e, b))) : motive x :=
  Sum.casesOn (motive := fun x => motive x) x
    (fun d => Prod.casesOn (motive := fun d : StageDart k => motive (.inl d)) d fun e b => h_1 e b)
    fun d => Prod.casesOn (motive := fun d : StageDart r => motive (.inr d)) d fun e b => h_2 e b
/-- Numbering a dart and then reading the number gives the dart back. -/
theorem allocation._proof_11 : Function.LeftInverse (α := StageDart k ⊕ StageDart r)
    (fun d : StageDart (k + r) => if h : d.1.val < k then Sum.inl (⟨d.1.val, h⟩, d.2)
      else Sum.inr (⟨d.1.val - k, allocation._proof_8 k r d h⟩, d.2))
    (fun x => allocation.match_1 k r (fun _ => StageDart (k + r)) x
      (fun e b => (⟨e.val, allocation._proof_4 k r e⟩, b))
      fun e b => (⟨k + e.val, allocation._proof_6 k r e⟩, b)) := by sorry
/-- Reading a number and then numbering the dart gives the number back. -/
theorem allocation._proof_13 : Function.RightInverse (α := StageDart k ⊕ StageDart r)
    (fun d : StageDart (k + r) => if h : d.1.val < k then Sum.inl (⟨d.1.val, h⟩, d.2)
      else Sum.inr (⟨d.1.val - k, allocation._proof_8 k r d h⟩, d.2))
    (fun x => allocation.match_1 k r (fun _ => StageDart (k + r)) x
      (fun e b => (⟨e.val, allocation._proof_4 k r e⟩, b))
      fun e b => (⟨k + e.val, allocation._proof_6 k r e⟩, b)) := by sorry
/-- Numbers the darts when `r` edges are added to `k` edges: new edge `j` becomes edge `k + j`. -/
def allocation : StageDart k ⊕ StageDart r ≃ StageDart (k + r) where
  toFun x := allocation.match_1 k r (fun _ => StageDart (k + r)) x
    (fun e b => (⟨e.val, allocation._proof_4 k r e⟩, b))
    fun e b => (⟨k + e.val, allocation._proof_6 k r e⟩, b)
  invFun d := if h : d.1.val < k then Sum.inl (⟨d.1.val, h⟩, d.2)
    else Sum.inr (⟨d.1.val - k, allocation._proof_8 k r d h⟩, d.2)
  left_inv := allocation._proof_11 k r
  right_inv := allocation._proof_13 k r
/-- Combines the cyclic orders `σ` of old darts and `τ` of new darts, inserting the new dart `x`
just after `a` and `y` just before `b`. -/
def pairSplice {D F : Type*} [DecidableEq D] [DecidableEq F] (σ : Equiv.Perm D) (τ : Equiv.Perm F)
    (a b : D) (x y : F) : Equiv.Perm (D ⊕ F) :=
  insertBefore (insertAfter (Equiv.sumCongr σ τ) (.inl a) (.inr x)) (.inl b) (.inr y)
variable (σ : Equiv.Perm (StageDart k))
/-- The rotation after adding one edge with its west end just before dart `A` (a down step). -/
def pendant (A : StageDart k) : Equiv.Perm (StageDart (k + 1)) :=
  (allocation k 1).permCongr
    (insertBefore (Equiv.sumCongr σ (Equiv.refl _)) (.inl A) (.inr (0, false)))
/-- The rotation after a left step that uses an upper-left edge: the new active edge comes just
after dart `e` at its west end and just before dart `A` at its east end. -/
def leftExisting (e A : StageDart k) : Equiv.Perm (StageDart (k + 1)) :=
  (allocation k 1).permCongr (pairSplice σ (Equiv.refl _) e A (0, false) (0, true))
/-- The rotation after a left step that adds a missing edge: it comes just after dart `a`, the new
active edge just before dart `A`, and both start at the new vertex. -/
def leftFresh (a A : StageDart k) : Equiv.Perm (StageDart (k + 2)) :=
  (allocation k 2).permCongr
    (pairSplice σ (Equiv.swap (0, false) (1, false)) a A (1, true) (0, true))
/-- The rotation after an up step: the new active edge comes just after dart `a`, the new missing
edge just before dart `A`, and they share the new vertex. -/
def up (a A : StageDart k) : Equiv.Perm (StageDart (k + 2)) :=
  (allocation k 2).permCongr
    (pairSplice σ (Equiv.swap (0, true) (1, false)) a A (0, false) (1, true))
/-- Views a rotation of a map with `k` edges as one with `l` edges, when `k = l`. -/
def resize {k l : ℕ} (h : k = l) (σ : Equiv.Perm (StageDart k)) : Equiv.Perm (StageDart l) := h ▸ σ
variable (s : State) (c : Fin 3)
/-- A down step with empty upper-right boundary adds one edge. -/
theorem step._proof_5 (hc : kmswCodeStep c = .down) (hr : s.UR = []) :
    s.nextEdge + 1 = (kmswStep s c).nextEdge := by sorry
/-- A down step with nonempty upper-right boundary adds no edge. -/
theorem step._proof_6 (hc : kmswCodeStep c = .down) (head : ℕ) (tail : List ℕ)
    (hr : s.UR = head :: tail) : s.nextEdge = (kmswStep s c).nextEdge := by sorry
/-- A left step that cannot use an upper-left edge adds two edges. -/
theorem step._proof_7 (hc : kmswCodeStep c = .left) (hl : s.UL.dropLast.reverse = []) :
    s.nextEdge + 2 = (kmswStep s c).nextEdge := by sorry
/-- A left step that uses an upper-left edge adds one edge. -/
theorem step._proof_9 (hc : kmswCodeStep c = .left) (e : ℕ) (es : List ℕ)
    (hl : s.UL.dropLast.reverse = e :: es) : s.nextEdge + 1 = (kmswStep s c).nextEdge := by sorry
/-- An up step adds two edges. -/
theorem step._proof_10 (hc : kmswCodeStep c = .up) :
    s.nextEdge + 2 = (kmswStep s c).nextEdge := by sorry
/-- The rotation after one KMSW step from the map `s` with rotation `σ`. -/
def step (s : State) (ha : s.active < s.nextEdge) (hu : ∀ e ∈ s.UL, e < s.nextEdge)
    (σ : Equiv.Perm (StageDart s.nextEdge)) (c : Fin 3) :
    Equiv.Perm (StageDart (kmswStep s c).nextEdge) :=
  match hc : kmswCodeStep c with
  | .down => match hr : s.UR with
    | [] => resize (step._proof_5 s c hc hr) (pendant s.nextEdge σ (⟨s.active, ha⟩, true))
    | head :: tail => resize (step._proof_6 s c hc head tail hr) σ
  | .left => match hl : s.UL.dropLast.reverse with
    | [] => resize (step._proof_7 s c hc hl)
        (leftFresh s.nextEdge σ (⟨s.active, ha⟩, false) (⟨s.active, ha⟩, true))
    | e :: es =>
      have he : e < s.nextEdge := hu e (List.dropLast_subset _
        (List.mem_reverse.mp (by rw [hl]; exact List.mem_cons_self)))
      resize (step._proof_9 s c hc e es hl)
        (leftExisting s.nextEdge σ (⟨e, he⟩, false) (⟨s.active, ha⟩, true))
  | .up => resize (step._proof_10 s c hc)
      (up s.nextEdge σ (⟨s.active, ha⟩, false) (⟨s.active, ha⟩, true))
end StageRotation
/-- The upper-left boundary edges are edges of the map. -/
theorem stageRotation_UL_bound (w : ℕ → Fin 3) (n : ℕ) :
    ∀ e ∈ (kmswStage w n).UL, e < (kmswStage w n).nextEdge := by sorry
/-- Every edge that the procedure ever attaches to vertex `u` is already in `m_n`. -/
def kmswVertexComplete (w : ℕ → Fin 3) (n u : ℕ) : Prop :=
  ∀ e, edgeWest w e = u ∨ edgeEast w e = u → e < (kmswStage w n).nextEdge
/-- How the map `F` built from time `s` on sits in the map `G` built from time 0. `φ` sends edges of
`F` to edges of `G`. `A`, `B`: upper-left and upper-right edges of time `s` not yet met by `F`;
`YL`, `YR`: lower-left and lower-right edges of `F` glued to such edges; `XL`, `XR`: those that are
new boundary edges of `G`. -/
structure KMSWWindowPatchData where
  φ : ℕ → ℕ
  (A B YL YR XL XR : List ℕ)
end DirectedDistances.KMSW
/-! ## The whole-plane map `M_{-∞,∞}` (Remark 3.4) -/
section
set_option bootstrap.genMatcherCode false -- compiles `match` here exactly as in the Solution
namespace DLQG1.Palomar.Model
open DirectedDistances DirectedDistances.KMSW DirectedDistances.RandomWalk MeasureTheory
/-- The law of the increments of the walk of Proposition 3.9: independent uniform codes, indexed by
the integers. For this walk `M_{-∞,∞}` is the UIBOT. -/
def RandomWalk.wholePlaneIIDCodeMeasure : Measure (ℤ → Fin 3) :=
  Measure.infinitePi (fun _ : ℤ => uniformCodeMeasure)
/-- The law of the increments is a probability measure. -/
theorem RandomWalk.wholePlaneIIDCodeMeasure_isProbabilityMeasure :
    IsProbabilityMeasure RandomWalk.wholePlaneIIDCodeMeasure := by sorry
attribute [instance] RandomWalk.wholePlaneIIDCodeMeasure_isProbabilityMeasure
namespace KMSW
/-- The rotation of `m_n`: it sends a dart to the next dart counterclockwise around its vertex. -/
def stageRot (w : ℕ → Fin 3) : (n : ℕ) → Equiv.Perm (StageDart (kmswStage w n).nextEdge)
  | 0 => 1
  | n + 1 => StageRotation.step (kmswStage w n)
      (act_lt_nextEdge w (le_refl n)) (stageRotation_UL_bound w n) (stageRot w n) (w n)
variable (w : ℕ → Fin 3) (hfin : ∀ v, {e : ℕ | ∃ n, e < (kmswStage w n).nextEdge ∧
    ((kmswStage w n).west e = v ∨ (kmswStage w n).east e = v)}.Finite)
include hfin in
/-- If all degrees are finite, exactly one permutation agrees with the rotation of `m_n` around
every vertex whose edges are all in `m_n`. -/
theorem kmswInfRot_existsUnique : ∃! σ : Equiv.Perm (ℕ × Bool),
    (∀ n (x : StageDart (kmswStage w n).nextEdge),
      kmswVertexComplete w n (stageEndpoint (kmswStage w n) x) →
      σ (x.1.val, x.2) = ((stageRot w n x).1.val, (stageRot w n x).2)) ∧
    (∀ n (x : StageDart (kmswStage w n).nextEdge),
      kmswVertexComplete w n (stageEndpoint (kmswStage w n) x) →
      σ.symm (x.1.val, x.2) =
        (((stageRot w n).symm x).1.val, ((stageRot w n).symm x).2)) := by sorry
/-- The rotation of the infinite map built by `w` (Remark 3.4): this permutation. -/
def kmswInfRot : Equiv.Perm (ℕ × Bool) := (kmswInfRot_existsUnique w hfin).exists.choose
/-- Updates this record for one KMSW step `c` of both maps: a new edge of `F` is sent to the new
edge of `G`, or to the next edge of `A` or `B` if `G` reuses that one. -/
def KMSWWindowPatchData.step (G F : State) (c : Step)
    (d : KMSWWindowPatchData) : KMSWWindowPatchData :=
  let alloc := fun e => if e < F.nextEdge then d.φ e else G.nextEdge + (e - F.nextEdge)
  match c with
  | .down => match F.UR with
    | _ :: _ => d
    | [] => match d.B with
      | [] => { d with φ := alloc, XR := d.XR ++ [F.nextEdge] }
      | q :: bs => { d with φ := fun e => if e < F.nextEdge then d.φ e else q
                            B := bs, YR := d.YR ++ [F.nextEdge] }
  | .up => { d with φ := alloc }
  | .left => match F.UL.dropLast.reverse with
    | _ :: _ => { d with φ := alloc }
    | [] => match d.A.reverse with
      | [] => { d with φ := alloc, XL := (F.nextEdge + 1) :: d.XL }
      | q :: es => { d with
          φ := fun e => if e < F.nextEdge then d.φ e else if e = F.nextEdge then G.nextEdge else q
          A := es.reverse, YL := (F.nextEdge + 1) :: d.YL }
/-- This record `j` steps after time `s`. At `j = 0` the root edge of `F` is sent to `λ_s`. -/
def kmswWindowPatchData (w : ℕ → Fin 3) (s : ℕ) : ℕ → KMSWWindowPatchData
  | 0 => ⟨fun _ => (kmswStage w s).active,
      (kmswStage w s).UL.dropLast, (kmswStage w s).UR, [], [], [], []⟩
  | j + 1 => KMSWWindowPatchData.step (kmswStage w (s + j))
      (kmswStage (fun i => w (s + i)) j) (kmswCodeStep (w (s + j))) (kmswWindowPatchData w s j)
/-- The matching map on vertices, from `F` to `G`, after `j` steps. -/
def kmswWindowPatchVertexMap (w : ℕ → Fin 3) (s : ℕ) : ℕ → (ℕ → ℕ)
  | 0 => fun v => if v = 0 then (kmswStage w s).west (kmswStage w s).active
      else (kmswStage w s).east (kmswStage w s).active
  | j + 1 =>
      let G := kmswStage w (s + j); let F := kmswStage (fun i => w (s + i)) j
      let d := kmswWindowPatchData w s j; let ψ := kmswWindowPatchVertexMap w s j
      let extend := fun z v => if v < F.nextVertex then ψ v else z
      match kmswCodeStep (w (s + j)) with
      | .down => match F.UR with
        | _ :: _ => ψ
        | [] => match d.B with
          | [] => extend G.nextVertex
          | q :: _ => extend (G.east q)
      | .up => extend G.nextVertex
      | .left => match F.UL.dropLast.reverse with
        | _ :: _ => ψ
        | [] => match d.A.reverse with
          | [] => extend G.nextVertex
          | q :: _ => extend (G.west q)
/-- The edge of the infinite map built from time 0 that is edge `e` of the one built from `s` on. -/
def kmswWindowEdgeMapInf (w : ℕ → Fin 3) (s e : ℕ) : ℕ := (kmswWindowPatchData w s e).φ e
/-- The same for vertices (vertex `v` exists after `4v + 1` steps). -/
def kmswWindowVertexMapInf (w : ℕ → Fin 3) (s v : ℕ) : ℕ :=
  kmswWindowPatchVertexMap w s (4 * v + 1) v
variable (W : ℤ → Fin 3)
/-- The increment codes of the two-sided walk `W` from time `-N` on. They build `M_{-N,∞}`. -/
def shiftedStream (N : ℕ) : ℕ → Fin 3 := fun i => W ((i : ℤ) - N)
/-- The inclusion of `M_{-N,∞}` in the larger map `M_{-N',∞}`, on edges. -/
def wholePlaneEdgeTrans (N N' : ℕ) (_h : N ≤ N') : ℕ → ℕ :=
  kmswWindowEdgeMapInf (shiftedStream W N') (N' - N)
/-- The inclusion of `M_{-N,∞}` in the larger map `M_{-N',∞}`, on vertices. -/
def wholePlaneVertexTrans (N N' : ℕ) (_h : N ≤ N') : ℕ → ℕ :=
  kmswWindowVertexMapInf (shiftedStream W N') (N' - N)
/-- Edges `a = (N,e)` and `b` of two maps `M_{-N,∞}` agree in some larger map `M_{-M,∞}`. -/
def wholePlaneEdgeRel (a b : Σ _ : ℕ, ℕ) : Prop := ∃ M, ∃ ha : a.1 ≤ M, ∃ hb : b.1 ≤ M,
  wholePlaneEdgeTrans W a.1 M ha a.2 = wholePlaneEdgeTrans W b.1 M hb b.2
/-- Vertices `a = (N,v)` and `b` of two maps `M_{-N,∞}` agree in some larger map `M_{-M,∞}`. -/
def wholePlaneVertexRel (a b : Σ _ : ℕ, ℕ) : Prop := ∃ M, ∃ ha : a.1 ≤ M, ∃ hb : b.1 ≤ M,
  wholePlaneVertexTrans W a.1 M ha a.2 = wholePlaneVertexTrans W b.1 M hb b.2
/-- This is an equivalence relation. -/
theorem wholePlaneEdgeRel_equivalence : Equivalence (wholePlaneEdgeRel W) := by sorry
/-- This is an equivalence relation. -/
theorem wholePlaneVertexRel_equivalence : Equivalence (wholePlaneVertexRel W) := by sorry
/-- The equivalence relation "same edge of `M_{-∞,∞}`". -/
def wholePlaneEdgeSetoid : Setoid (Σ _ : ℕ, ℕ) := ⟨_, wholePlaneEdgeRel_equivalence W⟩
/-- The equivalence relation "same vertex of `M_{-∞,∞}`". -/
def wholePlaneVertexSetoid : Setoid (Σ _ : ℕ, ℕ) := ⟨_, wholePlaneVertexRel_equivalence W⟩
/-- The edges, missing or not, of `M_{-∞,∞}`, the increasing union of the maps `M_{-N,∞}`. -/
def WholePlaneEdge : Type := Quotient (wholePlaneEdgeSetoid W)
/-- The vertices of `M_{-∞,∞}`. -/
def WholePlaneVertex : Type := Quotient (wholePlaneVertexSetoid W)
/-- Edge `e` of `M_{-N,∞}`, as an edge of `M_{-∞,∞}`. -/
def wholePlaneEdgeι (N : ℕ) (e : ℕ) : WholePlaneEdge W :=
  Quotient.mk (wholePlaneEdgeSetoid W) ⟨N, e⟩
/-- Vertex `v` of `M_{-N,∞}`, as a vertex of `M_{-∞,∞}`. -/
def wholePlaneVertexι (N : ℕ) (v : ℕ) : WholePlaneVertex W :=
  Quotient.mk (wholePlaneVertexSetoid W) ⟨N, v⟩
/-- The west end of an edge does not depend on the map `M_{-N,∞}` in which it is read. -/
theorem wholePlaneEdgeRel_west (a b : Σ _ : ℕ, ℕ) (hab : wholePlaneEdgeRel W a b) :
    wholePlaneVertexι W a.1 (edgeWest (shiftedStream W a.1) a.2) =
      wholePlaneVertexι W b.1 (edgeWest (shiftedStream W b.1) b.2) := by sorry
/-- The east end of an edge does not depend on the map `M_{-N,∞}` in which it is read. -/
theorem wholePlaneEdgeRel_east (a b : Σ _ : ℕ, ℕ) (hab : wholePlaneEdgeRel W a b) :
    wholePlaneVertexι W a.1 (edgeEast (shiftedStream W a.1) a.2) =
      wholePlaneVertexι W b.1 (edgeEast (shiftedStream W b.1) b.2) := by sorry
/-- The west end of an edge of `M_{-∞,∞}` (its initial vertex, if it is not missing). -/
def wholePlaneEdgeWest : WholePlaneEdge W → WholePlaneVertex W :=
  Quotient.lift (fun a => wholePlaneVertexι W a.1 (edgeWest (shiftedStream W a.1) a.2))
    (wholePlaneEdgeRel_west W)
/-- The east end of an edge of `M_{-∞,∞}` (its terminal vertex, if it is not missing). -/
def wholePlaneEdgeEast : WholePlaneEdge W → WholePlaneVertex W :=
  Quotient.lift (fun a => wholePlaneVertexι W a.1 (edgeEast (shiftedStream W a.1) a.2))
    (wholePlaneEdgeRel_east W)
/-- Edge `e` of `M_{-N,∞}` is not missing in `M_{-L,∞}` for all large `L`. -/
def eventualPresence (N e : ℕ) : Prop := ∃ M, ∃ hNM : N ≤ M, ∀ L (hML : M ≤ L),
  EdgePresent (shiftedStream W L) (wholePlaneEdgeTrans W N L (hNM.trans hML) e)
/-- This does not depend on the map `M_{-N,∞}` in which the edge is read. -/
theorem eventualPresence_rel (a b : Σ _ : ℕ, ℕ) (hab : wholePlaneEdgeRel W a b) :
    eventualPresence W a.1 a.2 = eventualPresence W b.1 b.2 := by sorry
/-- The edge is not missing in `M_{-∞,∞}`. -/
def wholePlaneEdgePresent : WholePlaneEdge W → Prop :=
  Quotient.lift (fun a => eventualPresence W a.1 a.2) (eventualPresence_rel W)
/-- Every vertex of the infinite map built by `w` has finitely many edges, missing ones included. -/
def KMSWFiniteIncidence (w : ℕ → Fin 3) : Prop := ∀ v, {e : ℕ | ∃ n, e < (kmswStage w n).nextEdge ∧
  ((kmswStage w n).west e = v ∨ (kmswStage w n).east e = v)}.Finite
/-- Vertex `v` of `M_{-N,∞}`, seen in the larger map `M_{-N',∞}`, was created after time `-N`. -/
def wholePlaneFresh (N N' : ℕ) (h : N ≤ N') (v : ℕ) : Prop :=
  (kmswStage (shiftedStream W N') (N' - N)).nextVertex ≤ wholePlaneVertexTrans W N N' h v
/-- Two almost sure conditions used to define the rotation of `M_{-∞,∞}`: every `M_{-N,∞}` has
finite degrees, and for each vertex there is a time `-M` such that every `M_{-M',∞}` with `M' ≥ M`
creates it after time `-M`. -/
def WholePlaneRotationHypothesis : Prop := (∀ N, KMSWFiniteIncidence (shiftedStream W N)) ∧
  (∀ N v, ∃ M, ∃ hNM : N ≤ M, ∀ M' (hMM' : M ≤ M'),
    wholePlaneFresh W M M' hMM' (wholePlaneVertexTrans W N M hNM v))
/-- The inclusion of `M_{-N,∞}` in `M_{-N',∞}`, on darts. -/
def wholePlaneDartTrans (N N' : ℕ) (h : N ≤ N') (d : ℕ × Bool) : ℕ × Bool :=
  (wholePlaneEdgeTrans W N N' h d.1, d.2)
/-- A dart of `M_{-N,∞}`, as a dart of `M_{-∞,∞}`. -/
def wholePlaneDartι (N : ℕ) (d : ℕ × Bool) : WholePlaneEdge W × Bool :=
  (wholePlaneEdgeι W N d.1, d.2)
/-- The darts of `M_{-∞,∞}`: an edge with one of its ends, false for west and true for east. -/
def WholePlaneDart : Type := WholePlaneEdge W × Bool
variable (H : WholePlaneRotationHypothesis W)
/-- The rotation of `M_{-N,∞}`, or its inverse if `inv` is true. -/
def runRot (inv : Bool) (N : ℕ) : Equiv.Perm (ℕ × Bool) :=
  if inv then (kmswInfRot (shiftedStream W N) (H.1 N)).symm
  else kmswInfRot (shiftedStream W N) (H.1 N)
/-- For all large `M'`, `y` is the next dart after `d` in `M_{-M',∞}` (the previous if `inv`). -/
def eventualValue (inv : Bool) (N : ℕ) (d : ℕ × Bool) (y : WholePlaneDart W) : Prop :=
  ∃ M, ∃ hNM : N ≤ M, ∀ M' (hMM' : M ≤ M'),
    wholePlaneDartι W M' (runRot W H inv M' (wholePlaneDartTrans W N M' (hNM.trans hMM') d)) = y
/-- There is exactly one such dart. -/
theorem eventualValue_existsUnique (inv : Bool) (N : ℕ) (d : ℕ × Bool) :
    ∃! y, eventualValue W H inv N d y := by sorry
/-- This dart: the next one counterclockwise after `d` in `M_{-∞,∞}` (the previous if `inv`). -/
def value (inv : Bool) (N : ℕ) (d : ℕ × Bool) : WholePlaneDart W :=
  (eventualValue_existsUnique W H inv N d).exists.choose
/-- It does not depend on the map `M_{-N,∞}` in which the edge is read. -/
theorem value_rel (inv : Bool) (a b : Σ _ : ℕ, ℕ) (hab : wholePlaneEdgeRel W a b) (s : Bool) :
    value W H inv a.1 (a.2, s) = value W H inv b.1 (b.2, s) := by sorry
/-- The next dart counterclockwise around the same vertex of `M_{-∞,∞}`. -/
def wholePlaneRot : WholePlaneDart W → WholePlaneDart W := fun x =>
  Quotient.lift (fun a : Σ _ : ℕ, ℕ => value W H false a.1 (a.2, x.2))
    (fun a b hab => value_rel W H false a b hab x.2) x.1
/-- The previous dart counterclockwise around the same vertex of `M_{-∞,∞}`. -/
def wholePlaneRotInv : WholePlaneDart W → WholePlaneDart W := fun x =>
  Quotient.lift (fun a : Σ _ : ℕ, ℕ => value W H true a.1 (a.2, x.2))
    (fun a b hab => value_rel W H true a b hab x.2) x.1
/-- Going to the previous dart and then to the next one changes nothing. -/
theorem wholePlaneRot_comp_inv : wholePlaneRot W H ∘ wholePlaneRotInv W H = id := by sorry
/-- Going to the next dart and then to the previous one changes nothing. -/
theorem wholePlaneRotInv_comp_rot : wholePlaneRotInv W H ∘ wholePlaneRot W H = id := by sorry
/-- The rotation of `M_{-∞,∞}`: it sends each dart to the next one counterclockwise. -/
def wholePlaneRotation : Equiv.Perm (WholePlaneDart W) where
  toFun := wholePlaneRot W H
  invFun := wholePlaneRotInv W H
  left_inv := congrFun (wholePlaneRotInv_comp_rot W H)
  right_inv := congrFun (wholePlaneRot_comp_inv W H)
/-- Sends a dart to the dart at the other end of the same edge. -/
def wholePlaneDartFlip : Equiv.Perm (WholePlaneDart W) where
  toFun d := (d.1, !d.2)
  invFun d := (d.1, !d.2)
  left_inv := by rintro ⟨e, b⟩; cases b <;> rfl
  right_inv := by rintro ⟨e, b⟩; cases b <;> rfl
/-- The next dart along the face to the left of a dart: the previous dart at the other end. -/
def wholePlaneFaceSucc : Equiv.Perm (WholePlaneDart W) :=
  (wholePlaneRotation W H).symm * wholePlaneDartFlip W
/-- The vertex of `M_{-∞,∞}` at which a dart is based. -/
def wholePlaneDartVertex (d : WholePlaneDart W) : WholePlaneVertex W :=
  if d.2 then wholePlaneEdgeEast W d.1 else wholePlaneEdgeWest W d.1
/-- The dart is at the initial vertex of a non-missing edge. -/
def wholePlaneDartTail : WholePlaneDart W → Prop := fun d => ¬ d.2 ∧ wholePlaneEdgePresent W d.1
/-! ## The future map `M_{0,∞}` (Definition 1.3) -/
/-- `e` is the rightmost outgoing edge of `v`: going clockwise from `e` around `v`, the first
non-missing edge is incoming. -/
def wholePlaneRightmostOutgoingAt (v : WholePlaneVertex W) (e : WholePlaneEdge W) : Prop :=
  wholePlaneEdgePresent W e ∧ wholePlaneEdgeWest W e = v ∧ ∃ k : ℕ, 0 < k ∧
    (((wholePlaneRotation W H).symm ^ k) (e, false)).2 = true ∧
    wholePlaneEdgePresent W (((wholePlaneRotation W H).symm ^ k) (e, false)).1 ∧
    ∀ j : ℕ, 0 < j → j < k →
      ¬ wholePlaneEdgePresent W (((wholePlaneRotation W H).symm ^ j) (e, false)).1
/-- `e` is the leftmost incoming edge of `v`: going clockwise from `e` around `v`, the first
non-missing edge is outgoing. -/
def wholePlaneLeftmostIncomingAt (v : WholePlaneVertex W) (e : WholePlaneEdge W) : Prop :=
  wholePlaneEdgePresent W e ∧ wholePlaneEdgeEast W e = v ∧ ∃ k : ℕ, 0 < k ∧
    (((wholePlaneRotation W H).symm ^ k) (e, true)).2 = false ∧
    wholePlaneEdgePresent W (((wholePlaneRotation W H).symm ^ k) (e, true)).1 ∧
    ∀ j : ℕ, 0 < j → j < k →
      ¬ wholePlaneEdgePresent W (((wholePlaneRotation W H).symm ^ j) (e, true)).1
/-- The root edge `λ_0` of `M_{-∞,∞}`, the active edge at time 0. -/
def m0CutLambdaZero : WholePlaneEdge W := wholePlaneEdgeι W 0 0
/-- An infinite rightmost directed path: `edge i` is the rightmost outgoing edge of `vertex i` and
ends at `vertex (i + 1)`. -/
structure WholePlaneRightmostRay where
  vertex : ℕ → WholePlaneVertex W
  edge : ℕ → WholePlaneEdge W
  rightmost : ∀ i, wholePlaneRightmostOutgoingAt W H (vertex i) (edge i)
  target : ∀ i, wholePlaneEdgeEast W (edge i) = vertex (i + 1)
/-- The leftmost directed path from `-∞` to `v`, listed backwards from `v`: `edge i` is the leftmost
incoming edge of `vertex i` and starts at `vertex (i + 1)`. -/
structure M0CutLeftmostChain (v : WholePlaneVertex W) where
  vertex : ℕ → WholePlaneVertex W
  edge : ℕ → WholePlaneEdge W
  endpoint : vertex 0 = v
  leftmost : ∀ i, wholePlaneLeftmostIncomingAt W H (vertex i) (edge i)
  westEndpoint : ∀ i, wholePlaneEdgeWest W (edge i) = vertex (i + 1)
/-- `e` is on the path that cuts out `M_{0,∞}`: it is `λ_0`, or an edge of `β_0^R` (the rightmost
path from the end of `λ_0`) or of `β_0^L` (the leftmost path to its start). -/
def m0CutSeamEdge (e : WholePlaneEdge W) : Prop := e = m0CutLambdaZero W ∨
  (∃ P : WholePlaneRightmostRay W H, P.vertex 0 = wholePlaneEdgeEast W (m0CutLambdaZero W) ∧
    ∃ j, P.edge j = e) ∨
  ∃ P : M0CutLeftmostChain W H (wholePlaneEdgeWest W (m0CutLambdaZero W)), ∃ j, P.edge j = e
/-- The edges that are missing in `M_{0,∞}`: those of `β_0^L`, and those missing in `M_{-∞,∞}`. -/
def m0CutMissing (E : WholePlaneEdge W) : Prop :=
  (∃ P : M0CutLeftmostChain W H (wholePlaneEdgeWest W (m0CutLambdaZero W)), ∃ j, P.edge j = E) ∨
    ¬ wholePlaneEdgePresent W E
/-- The dart is at the initial vertex of an edge that is not missing in `M_{0,∞}`. -/
def m0CutTail (d : WholePlaneDart W) : Prop := wholePlaneDartTail W d ∧ ¬ m0CutMissing W H d.1
variable (S : WholePlaneEdge W → Prop)
/-- One move that stays to the left of the cut `S`: along the face to the left of dart `d`, or
across its edge if that edge is not in `S`. -/
def m0CutLeftStep (d e : WholePlaneDart W) : Prop :=
  e = wholePlaneFaceSucc W H d ∨ (e = wholePlaneDartFlip W d ∧ ¬ S d.1)
/-- The darts that such moves reach from the left sides of the edges of `S`. -/
def m0CutLeftDarts : Set (WholePlaneDart W) :=
  {d | ∃ e, S e ∧ Relation.ReflTransGen (m0CutLeftStep W H S) (e, false) d}
/-- The edges of `M_{-∞,∞}` on the cut `S` or to its left. -/
def m0CutLeftEdges : Set (WholePlaneEdge W) := Prod.fst '' m0CutLeftDarts W H S
/-- The vertices of `M_{-∞,∞}` on the cut `S` or to its left. -/
def m0CutLeftVertices : Set (WholePlaneVertex W) := wholePlaneDartVertex W '' m0CutLeftDarts W H S
/-- A non-missing edge of `M_{0,∞}`, on or to the left of the cut, is directed from `u` to `v`. -/
def m0CutDirectedStep (u v : WholePlaneVertex W) : Prop :=
  ∃ d : WholePlaneDart W, m0CutTail W H d ∧ d.1 ∈ m0CutLeftEdges W H S ∧
    wholePlaneEdgeWest W d.1 = u ∧ wholePlaneEdgeEast W d.1 = v
/-- There is a path of exactly `n` steps of the relation `R` from `u` to `v`. -/
def m0CutReachableLength {V : Type*} (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ x, m0CutReachableLength R n u x ∧ R x v
/-- There is a directed path from `u` to `v` in the map cut out by `S`. -/
def m0CutReachable (u v : WholePlaneVertex W) : Prop :=
  ∃ n, m0CutReachableLength (m0CutDirectedStep W H S) n u v
/-- `SDP(u,v)` in the map cut out by `S`: the least length of a directed path, `∞` if none. -/
def m0CutSDP (u v : WholePlaneVertex W) : ℕ∞ :=
  ⨅ n : ℕ, ⨅ (_ : m0CutReachableLength (m0CutDirectedStep W H S) n u v), (n : ℕ∞)
/-- `LDP(u,v)` in the map cut out by `S`: the supremum of the lengths of directed paths, `-∞` (`⊥`)
if there is none and `∞` if they are unbounded. -/
def m0CutLDP (u v : WholePlaneVertex W) : WithBot ℕ∞ :=
  ⨆ n : ℕ, ⨆ (_ : m0CutReachableLength (m0CutDirectedStep W H S) n u v), ((n : ℕ∞) : WithBot ℕ∞)
/-- The paths that cut out `M_{0,∞}`: `betaR` is `β_0^R`, the rightmost path from the end of `λ_0`,
and `betaL` is `β_0^L`, the leftmost path to the start of `λ_0`. -/
structure M0CutData where
  betaR : WholePlaneRightmostRay W H
  betaR_start : betaR.vertex 0 = wholePlaneEdgeEast W (m0CutLambdaZero W)
  betaL : M0CutLeftmostChain W H (wholePlaneEdgeWest W (m0CutLambdaZero W))
namespace M0CutData
variable {W : ℤ → Fin 3} {H : WholePlaneRotationHypothesis W}
/-- The edges of the cut: `λ_0`, `β_0^R` and `β_0^L`. -/
def seam (_D : M0CutData W H) : WholePlaneEdge W → Prop := m0CutSeamEdge W H
/-- The edges that are missing in `M_{0,∞}`. -/
def missing (_D : M0CutData W H) : WholePlaneEdge W → Prop := m0CutMissing W H
/-- The dart is at the initial vertex of an edge that is not missing in `M_{0,∞}`. -/
def tail (_D : M0CutData W H) : WholePlaneDart W → Prop := m0CutTail W H
/-- The root edge `λ_0` of `M_{0,∞}`, as a dart at its initial vertex `x_0`. -/
def rootDart (_D : M0CutData W H) : WholePlaneDart W := (m0CutLambdaZero W, false)
/-- The boundary vertex `x_k` of `M_{0,∞}`: `λ_0 = (x_0,x_1)`, then `x_2, x_3, ...` follow `β_0^R`,
and `x_{-1}, x_{-2}, ...` go back along `β_0^L`. -/
def x (D : M0CutData W H) (k : ℤ) : WholePlaneVertex W :=
  if k = 0 then wholePlaneEdgeWest W (m0CutLambdaZero W)
  else if k = 1 then wholePlaneEdgeEast W (m0CutLambdaZero W)
  else if 2 ≤ k then D.betaR.vertex (k - 1).toNat
  else D.betaL.vertex (-k).toNat
/-- The shortest directed distance SDP in `M_{0,∞}`. -/
def sdp (D : M0CutData W H) : WholePlaneVertex W → WholePlaneVertex W → ℕ∞ := m0CutSDP W H D.seam
/-- The longest directed distance LDP in `M_{0,∞}`. -/
def ldp (D : M0CutData W H) : WholePlaneVertex W → WholePlaneVertex W → WithBot ℕ∞ :=
  m0CutLDP W H D.seam
end M0CutData
variable (h : BoundaryHitWitnesses (shiftedStream W 0))
  (hLL : ∀ k : ℤ, k ≤ 0 → wholePlaneEdgePresent W (wholePlaneEdgeι W 0
    (kmswLLCreatedEdge (shiftedStream W 0) (boundaryHitTime (shiftedStream W 0) h (k - 1)))))
include h hLL in
/-- The two cutting paths exist under the almost sure conditions `H`, `h` and `hLL`. The last one
says that the edges of `β_0^L` are not missing in `M_{-∞,∞}`. -/
theorem m0CutData_nonempty : Nonempty (M0CutData W H) := by sorry
/-- The two cutting paths of `M_{0,∞}` for the walk `W`. -/
def m0CutData : M0CutData W H := Classical.choice (m0CutData_nonempty W H h hLL)
open scoped Classical in
/-- The boundary edge of `M_{0,∞}` between `x_k` and `x_{k+1}`: a missing edge for `k ≤ -1`, `λ_0`
for `k = 0`, and an edge of the lower-right boundary for `k ≥ 1`. -/
def boundaryOuterEdge (w : ℕ → Fin 3) (h : BoundaryHitWitnesses w) (k : ℤ) : ℕ :=
  if k ≤ -1 then kmswLLCreatedEdge w (boundaryHitTime w h k)
  else if 1 ≤ k then kmswRightBoundaryEdge w k.toNat
  else 0
end KMSW
/-! ## The Busemann functions -/
namespace PaperProofs
open KMSW
/-- `X` is the Busemann function of Theorem 1.4 for shortest paths: `X(0) = 0`, and for all `k`,
`k'` and all distinct vertices `y_1, y_2, ...` of `M_{0,∞}` reachable from both `x_k` and `x_k'`,
`X(k') - X(k) = SDP(x_k',y_j) - SDP(x_k,y_j)` for all large `j`. -/
def Section1.IsIdentifiedM0BusemannSDP {W : ℤ → Fin 3} {H : WholePlaneRotationHypothesis W}
    (D : M0CutData W H) (X : ℤ → ℤ) : Prop := X 0 = 0 ∧
  ∀ k k' : ℤ, ∀ y : ℕ → WholePlaneVertex W, Function.Injective y →
    (∀ j, m0CutReachable W H D.seam (D.x k) (y j) ∧ m0CutReachable W H D.seam (D.x k') (y j)) →
    ∃ N, ∀ j, N ≤ j →
      X k' - X k = ((D.sdp (D.x k') (y j)).toNat : ℤ) - ((D.sdp (D.x k) (y j)).toNat : ℤ)
/-- `X` is the Busemann function of Theorem 1.4 for longest paths: the same with
`X(k') - X(k) = LDP(x_k',y_j) - LDP(x_k,y_j)`, both distances being finite, for all large `j`. -/
def Section1.IsIdentifiedM0BusemannLDP {W : ℤ → Fin 3} {H : WholePlaneRotationHypothesis W}
    (D : M0CutData W H) (X : ℤ → ℤ) : Prop := X 0 = 0 ∧
  ∀ k k' : ℤ, ∀ y : ℕ → WholePlaneVertex W, Function.Injective y →
    (∀ j, m0CutReachable W H D.seam (D.x k) (y j) ∧ m0CutReachable W H D.seam (D.x k') (y j)) →
    ∃ N, ∀ j, N ≤ j → ∃ n n' : ℕ, D.ldp (D.x k') (y j) = ((n : ℕ∞) : WithBot ℕ∞) ∧
      D.ldp (D.x k) (y j) = ((n' : ℕ∞) : WithBot ℕ∞) ∧ X k' - X k = (n : ℤ) - (n' : ℤ)
/-- `M_{0,∞}` is well defined for the walk `W`, with Busemann function `X` for longest paths. -/
abbrev Section7.identifiedLDPWitness (W : ℤ → Fin 3) (X : ℤ → ℤ) : Prop :=
  ∃ H : WholePlaneRotationHypothesis W, ∃ h : BoundaryHitWitnesses (shiftedStream W 0),
  ∃ hLL : ∀ k : ℤ, k ≤ 0 → wholePlaneEdgePresent W (wholePlaneEdgeι W 0
    (kmswLLCreatedEdge (shiftedStream W 0) (boundaryHitTime (shiftedStream W 0) h (k - 1)))),
  Section1.IsIdentifiedM0BusemannLDP (m0CutData W H h hLL) X
/-- `M_{0,∞}` is well defined for the walk `W`, with Busemann function `X` for shortest paths. -/
abbrev Section7.identifiedSDPWitness (W : ℤ → Fin 3) (X : ℤ → ℤ) : Prop :=
  ∃ H : WholePlaneRotationHypothesis W, ∃ h : BoundaryHitWitnesses (shiftedStream W 0),
  ∃ hLL : ∀ k : ℤ, k ≤ 0 → wholePlaneEdgePresent W (wholePlaneEdgeι W 0
    (kmswLLCreatedEdge (shiftedStream W 0) (boundaryHitTime (shiftedStream W 0) h (k - 1)))),
  Section1.IsIdentifiedM0BusemannSDP (m0CutData W H h hLL) X
/-- The Busemann function for longest paths, given `W` (0 if there is none, with probability 0). -/
def Section7.identifiedLDPBusemann (W : ℤ → Fin 3) : ℤ → ℤ := by
  classical exact if hW : ∃ X : ℤ → ℤ, identifiedLDPWitness W X then hW.choose else fun _ => 0
/-- The Busemann function for shortest paths, given `W` (0 if there is none, with probability 0). -/
def Section7.identifiedSDPBusemann (W : ℤ → Fin 3) : ℤ → ℤ := by
  classical exact if hW : ∃ X : ℤ → ℤ, identifiedSDPWitness W X then hW.choose else fun _ => 0
end PaperProofs
end DLQG1.Palomar.Model
end
/-! ## Local Skorokhod topology and stable processes (Theorem 1.6) -/
namespace DLQG1.Palomar.Model.Probability
open MeasureTheory Filter TopologicalSpace
open scoped Topology
/-- The time window `[0,T]`. -/
abbrev J1Window (T : ℝ) := Set.Icc (0 : ℝ) T
/-- Càdlàg paths (right-continuous with left limits) from `[0,T]` to the real line. -/
abbrev CadlagWindow (T : ℝ) := {f : J1Window T → ℝ // IsCadlag f}
/-- Time changes: increasing bijections of `[0,T]`. -/
abbrev J1TimeChange (T : ℝ) := OrderIso (J1Window T) (J1Window T)
/-- The Skorokhod J1 distance between two paths on `[0,T]`: the infimum over time changes `φ` of the
larger of `sup |φ(t) - t|` and `sup |f(φ(t)) - g(t)|`. -/
def j1WindowDist {T : ℝ} (_hT : 0 < T) (f g : CadlagWindow T) : ℝ :=
  ⨅ φ : J1TimeChange T, max (⨆ t : J1Window T, |((φ t : ℝ) - (t : ℝ))|)
    (⨆ t : J1Window T, |f.1 (φ t) - g.1 t|)
/-- Càdlàg paths from `[0,∞)` to the real line. -/
abbrev CadlagLocal := {f : Set.Ici (0 : ℝ) → ℝ // IsCadlag f}
/-- The cutoff function equal to 1 on `[0,n]`, 0 after `n + 1`, and linear in between. -/
def localCutoff (n : ℕ) (t : Set.Ici (0 : ℝ)) : ℝ := max 0 (min 1 ((n : ℝ) + 1 - (t : ℝ)))
/-- A time in `[0,T]`, as a time in `[0,∞)`. -/
def localWindowTime {T : ℝ} (t : J1Window T) : Set.Ici (0 : ℝ) := ⟨t.1, t.2.1⟩
/-- The path `x` multiplied by the cutoff is càdlàg. -/
theorem cutoffWindow_isCadlag (n : ℕ) (x : CadlagLocal) :
    IsCadlag (fun t : J1Window ((n : ℝ) + 1) =>
      x.1 (localWindowTime t) * localCutoff n (localWindowTime t)) := by sorry
/-- The path `x` multiplied by the cutoff, on `[0,n + 1]`. -/
def cutoffWindow (n : ℕ) (x : CadlagLocal) : CadlagWindow ((n : ℝ) + 1) :=
  ⟨fun t => x.1 (localWindowTime t) * localCutoff n (localWindowTime t), cutoffWindow_isCadlag n x⟩
/-- `2 ^ (-n-1)` times the J1 distance on `[0,n + 1]` between the cut-off paths, capped at 1. -/
def localJ1Term (n : ℕ) (x y : CadlagLocal) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1) * min 1 (j1WindowDist (by positivity) (cutoffWindow n x) (cutoffWindow n y))
/-- The local Skorokhod J1 distance between paths on `[0,∞)`: the sum of these terms. -/
def j1LocalDist (x y : CadlagLocal) : ℝ := ∑' n : ℕ, localJ1Term n x y
/-- A path is at distance 0 from itself. -/
theorem j1LocalDist_self (x : CadlagLocal) : j1LocalDist x x = 0 := by sorry
/-- This distance is symmetric. -/
theorem j1LocalDist_symm (x y : CadlagLocal) : j1LocalDist x y = j1LocalDist y x := by sorry
/-- This distance satisfies the triangle inequality. -/
theorem j1LocalDist_triangle (x y z : CadlagLocal) :
    j1LocalDist x z ≤ j1LocalDist x y + j1LocalDist y z := by sorry
/-- Paths at distance 0 are equal. -/
theorem j1LocalDist_eq_zero_iff (x y : CadlagLocal) : j1LocalDist x y = 0 ↔ x = y := by sorry
/-- Paths on `[0,∞)`, as a metric space with the local Skorokhod J1 distance. -/
@[instance_reducible] instance j1LocalMetricSpace : MetricSpace CadlagLocal where
  dist := j1LocalDist
  dist_self := j1LocalDist_self
  dist_comm := j1LocalDist_symm
  dist_triangle := j1LocalDist_triangle
  eq_of_dist_eq_zero := fun h => (j1LocalDist_eq_zero_iff _ _).mp h
/-- The local Skorokhod topology on paths on `[0,∞)`. -/
@[instance_reducible] instance j1LocalTopologicalSpace : TopologicalSpace CadlagLocal :=
  j1LocalMetricSpace.toUniformSpace.toTopologicalSpace
/-- The Borel σ-algebra of this topology. -/
@[instance_reducible] instance j1LocalMeasurableSpace : MeasurableSpace CadlagLocal := borel _
/-- Càdlàg paths on `[0,∞)` that start at 0. -/
abbrev CadlagLocalZero := {x : CadlagLocal // x.1 ⟨0, le_rfl⟩ = 0}
/-- Càdlàg paths from the real line to itself: the space in which Theorem 1.6 takes place. -/
abbrev WholeLineCadlag := {f : ℝ → ℝ // IsCadlag f}
/-- The cutoff function equal to 1 on `[-m,m]`, 0 outside `[-m-1,m+1]`, and linear in between. -/
def wholeLineJ1Cutoff (m : ℕ) (t : ℝ) : ℝ := max 0 (min 1 ((m : ℝ) + 1 - |t|))
/-- Shifts a time in `[0,2m + 2]` to a time in `[-m-1,m+1]`. -/
def wholeLineJ1WindowTime (m : ℕ) (u : J1Window (2 * ((m : ℝ) + 1))) : ℝ := (u : ℝ) - ((m : ℝ) + 1)
/-- The path `f` multiplied by the cutoff is càdlàg. -/
theorem wholeLineJ1WindowPath_cadlag (m : ℕ) (f : WholeLineCadlag) :
    IsCadlag (fun u : J1Window (2 * ((m : ℝ) + 1)) =>
      wholeLineJ1Cutoff m (wholeLineJ1WindowTime m u) * f.1 (wholeLineJ1WindowTime m u)) := by sorry
/-- The path `f` multiplied by the cutoff, on `[-m-1,m+1]`, with time shifted to start at 0. -/
def wholeLineJ1WindowPath (m : ℕ) (f : WholeLineCadlag) : CadlagWindow (2 * ((m : ℝ) + 1)) :=
  ⟨_, wholeLineJ1WindowPath_cadlag m f⟩
/-- The J1 distance between the cut-off paths `f` and `g` on `[-m-1,m+1]`. -/
def wholeLineJ1WindowDistance (m : ℕ) (f g : WholeLineCadlag) : ℝ :=
  j1WindowDist (by positivity : 0 < 2 * ((m : ℝ) + 1))
    (wholeLineJ1WindowPath m f) (wholeLineJ1WindowPath m g)
/-- `2 ^ (-m-1)` times this distance, capped at 1. -/
def wholeLineLocalJ1Term (m : ℕ) (f g : WholeLineCadlag) : ℝ :=
  (1 / 2 : ℝ) ^ (m + 1) * min 1 (wholeLineJ1WindowDistance m f g)
/-- The local Skorokhod J1 distance between paths on the real line: the sum of these terms. -/
def wholeLineLocalJ1Distance (f g : WholeLineCadlag) : ℝ := ∑' m : ℕ, wholeLineLocalJ1Term m f g
/-- A path is at distance 0 from itself. -/
theorem wholeLineLocalJ1Distance_self (x : WholeLineCadlag) :
    wholeLineLocalJ1Distance x x = 0 := by sorry
/-- This distance is symmetric. -/
theorem wholeLineLocalJ1Distance_symm (x y : WholeLineCadlag) :
    wholeLineLocalJ1Distance x y = wholeLineLocalJ1Distance y x := by sorry
/-- This distance satisfies the triangle inequality. -/
theorem wholeLineLocalJ1Distance_triangle (x y z : WholeLineCadlag) : wholeLineLocalJ1Distance x z ≤
    wholeLineLocalJ1Distance x y + wholeLineLocalJ1Distance y z := by sorry
/-- Paths at distance 0 are equal. -/
theorem wholeLineLocalJ1Distance_eq_zero_iff (x y : WholeLineCadlag) :
    wholeLineLocalJ1Distance x y = 0 ↔ x = y := by sorry
/-- Paths on the real line, as a metric space with the local Skorokhod J1 distance. -/
@[instance_reducible] instance wholeLineLocalMetricSpace : MetricSpace WholeLineCadlag where
  dist := wholeLineLocalJ1Distance
  dist_self := wholeLineLocalJ1Distance_self
  dist_comm := wholeLineLocalJ1Distance_symm
  dist_triangle := wholeLineLocalJ1Distance_triangle
  eq_of_dist_eq_zero := fun h => (wholeLineLocalJ1Distance_eq_zero_iff _ _).mp h
/-- The local Skorokhod topology on the real line, used in Theorem 1.6. -/
@[instance_reducible] instance wholeLineLocalTopologicalSpace : TopologicalSpace WholeLineCadlag :=
  wholeLineLocalMetricSpace.toUniformSpace.toTopologicalSpace
/-- The Borel σ-algebra of this topology. -/
@[instance_reducible] instance wholeLineLocalMeasurableSpace :
    MeasurableSpace WholeLineCadlag := borel _
/-- The σ-algebra on paths on the real line is the Borel σ-algebra. -/
instance wholeLineLocalBorelSpace : BorelSpace WholeLineCadlag := ⟨rfl⟩
/-- The left limits `y(s-)` of a path `y` on `[0,∞)`, used to run it backwards in time. -/
def leftLimitReversal (y : CadlagLocal) : Set.Ici (0 : ℝ) → ℝ := fun s => y.1.leftLim s
/-- Joins two paths that start at 0: `x(t)` for `t ≥ 0`, the left limit `y((-t)-)` for `t < 0`. -/
def wholeLineGlue (x y : CadlagLocal)
    (_hx0 : x.1 ⟨0, le_rfl⟩ = 0) (_hy0 : y.1 ⟨0, le_rfl⟩ = 0) : ℝ → ℝ :=
  fun t => if ht : t ∈ Set.Ici (0 : ℝ) then x.1 ⟨t, ht⟩ else
    leftLimitReversal y ⟨-t, neg_nonneg.mpr (le_of_lt (lt_of_not_ge (by simpa using ht)))⟩
/-- The joined path is càdlàg. -/
theorem wholeLineGlue_isCadlag (x y : CadlagLocal) (hx0 : x.1 ⟨0, le_rfl⟩ = 0)
    (hy0 : y.1 ⟨0, le_rfl⟩ = 0) : IsCadlag (wholeLineGlue x y hx0 hy0) := by sorry
/-- The joined path, as a càdlàg path on the real line. -/
def wholeLineGlueCadlag (x y : CadlagLocal) (hx0 : x.1 ⟨0, le_rfl⟩ = 0)
    (hy0 : y.1 ⟨0, le_rfl⟩ = 0) : WholeLineCadlag :=
  ⟨wholeLineGlue x y hx0 hy0, wholeLineGlue_isCadlag x y hx0 hy0⟩
/-- The joined path of a pair: the first path is used for `t ≥ 0` and the second for `t < 0`. -/
def wholeLineGlueZero (p : CadlagLocalZero × CadlagLocalZero) : WholeLineCadlag :=
  wholeLineGlueCadlag p.1.val p.2.val p.1.property p.2.property
/-- The product of two probability measures: the joint law of independent variables. -/
def probabilityProduct {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : ProbabilityMeasure (X × Y) :=
  ⟨(μ : Measure X).prod (ν : Measure Y), inferInstance⟩
/-- The rescaled step path of a function on the integers is càdlàg. -/
theorem floorStep_isCadlag (X : ℤ → ℝ) (a b : ℝ) (hb : 0 < b) :
    IsCadlag (fun t : ℝ => a * X ⌊b * t⌋) := by sorry
/-- The rescaled path of Theorem 1.6 for longest paths: `t ↦ k ^ (-3/2) X(⌊kt⌋)`, `k = n + 1`. -/
def ldpScalingPath (X : ℤ → ℤ) (n : ℕ) : WholeLineCadlag :=
  ⟨fun t => ((n + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * (X ⌊((n + 1 : ℕ) : ℝ) * t⌋ : ℝ),
    floorStep_isCadlag (fun j => (X j : ℝ)) _ _ (by positivity)⟩
/-- The rescaled path of Theorem 1.6 for shortest paths: `t ↦ k ^ (-3/4) X(⌊kt⌋)`, `k = n + 1`. -/
def sdpScalingPath (X : ℤ → ℤ) (n : ℕ) : WholeLineCadlag :=
  ⟨fun t => ((n + 1 : ℕ) : ℝ) ^ (-3 / 4 : ℝ) * (X ⌊((n + 1 : ℕ) : ℝ) * t⌋ : ℝ),
    floorStep_isCadlag (fun j => (X j : ℝ)) _ _ (by positivity)⟩
end DLQG1.Palomar.Model.Probability

namespace DLQG1.Palomar.Model.PaperProofs.Section1
open MeasureTheory Measure Filter Probability RandomWalk Section7
/-- `μ` is the law of a process with stationary independent increments and
`E[exp(iu(X(t) - X(s)))] = exp(-(t - s)Ψ(u))`: for all `0 = t_0 ≤ ... ≤ t_k`, the joint
characteristic function of the increments is the product of these factors. -/
def StablePartitionLaw (Ψ : ℝ → ℂ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  ∀ (k : ℕ) (t : Fin (k + 1) → Set.Ici (0 : ℝ)), (t 0 : ℝ) = 0 → Monotone t → ∀ u : Fin k → ℝ,
    (∫ x : CadlagLocalZero, Complex.exp
      (((∑ j : Fin k, u j * (x.1.1 (t j.succ) - x.1.1 (t j.castSucc)) : ℝ) : ℂ) * Complex.I)
        ∂(μ : Measure CadlagLocalZero)) =
      ∏ j : Fin k, Complex.exp (-((((t j.succ : ℝ) - (t j.castSucc : ℝ) : ℝ) : ℂ) * Ψ (u j)))
/-- `μ` is the law of minus a 2/3-stable subordinator:
`Ψ(u) = (a/2) |u| ^ (2/3) (1 + i √3 sign u)` with `a > 0`. -/
def LdpStableHalfLaw (a : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  0 < a ∧ StablePartitionLaw (fun u => ((a / 2 : ℝ) : ℂ) * (|u| ^ (2 / 3 : ℝ) : ℝ) *
    (1 + Complex.I * (Real.sqrt 3 : ℂ) *
      ((if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0) : ℂ))) μ
/-- `μ` is the law of a 4/3-stable Lévy process with only upward jumps:
`Ψ(u) = (b/2) |u| ^ (4/3) (1 + i √3 sign u)` with `b > 0`. -/
def SdpStableHalfLaw (b : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  0 < b ∧ StablePartitionLaw (fun u => ((b / 2 : ℝ) : ℂ) * (|u| ^ (4 / 3 : ℝ) : ℝ) *
    (1 + Complex.I * (Real.sqrt 3 : ℂ) *
      ((if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0) : ℂ))) μ
/-- `μ` is the law of a symmetric `α`-stable Lévy process: `Ψ(u) = c |u| ^ α` with `c > 0`. -/
def SymmetricStableProcessLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  0 < α ∧ α ≤ 2 ∧ 0 < c ∧ StablePartitionLaw (fun u => (c : ℂ) * (|u| ^ α : ℝ)) μ
/-- The rescaled Busemann function for longest paths, as a function of the walk `W`. -/
def identifiedLDPScalingPath (n : ℕ) (W : ℤ → Fin 3) : WholeLineCadlag :=
  ldpScalingPath (identifiedLDPBusemann W) n
/-- The rescaled Busemann function for shortest paths, as a function of the walk `W`. -/
def identifiedSDPScalingPath (n : ℕ) (W : ℤ → Fin 3) : WholeLineCadlag :=
  sdpScalingPath (identifiedSDPBusemann W) n
/-- It is an almost everywhere measurable function of the walk. -/
theorem aemeasurable_identifiedLDPScalingPath (n : ℕ) :
    AEMeasurable (identifiedLDPScalingPath n) wholePlaneIIDCodeMeasure := by sorry
/-- It is an almost everywhere measurable function of the walk. -/
theorem aemeasurable_identifiedSDPScalingPath (n : ℕ) :
    AEMeasurable (identifiedSDPScalingPath n) wholePlaneIIDCodeMeasure := by sorry
/-- The law of the rescaled Busemann function of the UIBOT for longest paths. -/
def identifiedLDPScalingLaw (n : ℕ) : ProbabilityMeasure WholeLineCadlag :=
  ⟨wholePlaneIIDCodeMeasure.map (identifiedLDPScalingPath n),
    (isProbabilityMeasure_map_iff (aemeasurable_identifiedLDPScalingPath n)).2 inferInstance⟩
/-- The law of the rescaled Busemann function of the UIBOT for shortest paths. -/
def identifiedSDPScalingLaw (n : ℕ) : ProbabilityMeasure WholeLineCadlag :=
  ⟨wholePlaneIIDCodeMeasure.map (identifiedSDPScalingPath n),
    (isProbabilityMeasure_map_iff (aemeasurable_identifiedSDPScalingPath n)).2 inferInstance⟩
end DLQG1.Palomar.Model.PaperProofs.Section1
/-! ## The four theorems -/
namespace DLQG1.Palomar
open MeasureTheory ProbabilityTheory Filter Asymptotics Topology
open Model.KMSW Model.RandomWalk Model.Probability Model.PaperProofs.Section1
open Model.PaperProofs.Section7
open DirectedDistances.KMSW (PresentVertex EdgePresent BoundaryHitWitnesses kmswLLCreatedEdge
  boundaryHitTime boundaryVertex edgeWest edgeEast presentLdp boundaryPresentVertex
  futureMapRootDart)
/-- **Theorem 1.4.** Almost surely, for shortest and for longest directed paths, there is exactly
one Busemann function `X` on `M_{0,∞}` with `X(0) = 0` (last two lines). The same event shows that
`M_{0,∞}`, cut out of the UIBOT as in Definition 1.3, is the map built by the walk after time 0
(Lemma 3.10), with the same vertices, edges, missing edges, root, boundary vertices `x_k` and
distances, and that distances between vertices joined by a directed path are finite. -/
theorem thm_1_4 : ∀ᵐ W ∂wholePlaneIIDCodeMeasure,
    ∃ H : WholePlaneRotationHypothesis W, ∃ h : BoundaryHitWitnesses (shiftedStream W 0),
    ∃ hLL : ∀ k : ℤ, k ≤ 0 → wholePlaneEdgePresent W (wholePlaneEdgeι W 0
      (kmswLLCreatedEdge (shiftedStream W 0) (boundaryHitTime (shiftedStream W 0) h (k - 1)))),
    let w := shiftedStream W 0
    let V := wholePlaneVertexι W 0
    let E := wholePlaneEdgeι W 0
    let D := m0CutData W H h hLL
    (Function.Injective V ∧ Set.range V = m0CutLeftVertices W H (m0CutSeamEdge W H) ∧
      Function.Injective E ∧ Set.range E = m0CutLeftEdges W H (m0CutSeamEdge W H) ∧
      (∀ k, D.x k = V (boundaryVertex w h k)) ∧
      (D.rootDart = wholePlaneDartι W 0 futureMapRootDart ∧
        D.rootDart.1 = E 0 ∧ E 0 = m0CutLambdaZero W ∧
        wholePlaneEdgeWest W D.rootDart.1 = D.x 0 ∧ wholePlaneEdgeEast W D.rootDart.1 = D.x 1 ∧
        wholePlaneEdgePresent W D.rootDart.1 ∧ D.tail D.rootDart) ∧
      (∀ e, EdgePresent w e ↔ (wholePlaneEdgePresent W (E e) ∧
        ¬ ∃ k : ℤ, k ≤ -1 ∧ e = boundaryOuterEdge w h k)) ∧
      (∀ e, D.missing (E e) ↔ ∃ k : ℤ, k ≤ -1 ∧ e = boundaryOuterEdge w h k) ∧
      (∀ a b, m0CutDirectedStep W H (m0CutSeamEdge W H) (V a) (V b) ↔
        ∃ e, EdgePresent w e ∧ V (edgeWest w e) = V a ∧ V (edgeEast w e) = V b) ∧
      (∀ a b, D.sdp (V a) (V b) = DirectedDistances.sdp (⟨a⟩ : PresentVertex w) ⟨b⟩) ∧
      (∀ a b, D.ldp (V a) (V b) = presentLdp (⟨a⟩ : PresentVertex w) ⟨b⟩) ∧
      (∀ k k', D.sdp (D.x k) (D.x k') =
        DirectedDistances.sdp (boundaryPresentVertex w h k) (boundaryPresentVertex w h k')) ∧
      (∀ k k', D.ldp (D.x k) (D.x k') =
        presentLdp (boundaryPresentVertex w h k) (boundaryPresentVertex w h k'))) ∧
    Function.Injective D.x ∧
    Set.range D.x = {v | ∃ e, m0CutSeamEdge W H e ∧
      (wholePlaneEdgeWest W e = v ∨ wholePlaneEdgeEast W e = v)} ∧
    (∀ k : ℤ, m0CutSeamEdge W H (wholePlaneEdgeι W 0 (boundaryOuterEdge (shiftedStream W 0) h k)) ∧
      wholePlaneEdgeWest W
        (wholePlaneEdgeι W 0 (boundaryOuterEdge (shiftedStream W 0) h k)) = D.x k ∧
      wholePlaneEdgeEast W
        (wholePlaneEdgeι W 0 (boundaryOuterEdge (shiftedStream W 0) h k)) = D.x (k + 1)) ∧
    (wholePlaneEdgeι W 0 (boundaryOuterEdge (shiftedStream W 0) h 0) = m0CutLambdaZero W ∧
      m0CutSeamEdge W H (m0CutLambdaZero W) ∧ wholePlaneEdgeWest W (m0CutLambdaZero W) = D.x 0 ∧
      wholePlaneEdgeEast W (m0CutLambdaZero W) = D.x 1) ∧
    (∀ a b : WholePlaneVertex W, m0CutReachable W H D.seam a b → D.sdp a b ≠ ⊤) ∧
    (∀ a b : WholePlaneVertex W, m0CutReachable W H D.seam a b →
      ∃ n : ℕ, D.ldp a b = ((n : ℕ∞) : WithBot ℕ∞)) ∧
    (∃! X : ℤ → ℤ, IsIdentifiedM0BusemannSDP D X) ∧
    (∃! X : ℤ → ℤ, IsIdentifiedM0BusemannLDP D X) := by sorry
/-- **Theorem 1.6.** The rescaled Busemann functions converge in law, in the local Skorokhod
topology on the real line. For longest paths, `k ^ (-3/2) X(⌊kt⌋)` converges to minus a 2/3-stable
subordinator for `t ≥ 0`, joined to an independent symmetric 2/3-stable Lévy process run in `-t`
for `t < 0`. For shortest paths, `k ^ (-3/4) X(⌊kt⌋)` converges to a 4/3-stable Lévy process with
only upward jumps, joined in the same way to an independent symmetric 4/3-stable Lévy process. -/
theorem thm_1_6 :
    (∀ᵐ W ∂wholePlaneIIDCodeMeasure, identifiedLDPWitness W (identifiedLDPBusemann W)) ∧
    (∀ᵐ W ∂wholePlaneIIDCodeMeasure, identifiedSDPWitness W (identifiedSDPBusemann W)) ∧
    ∃ (a b : ℝ) (μL νL μS νS : ProbabilityMeasure CadlagLocalZero),
      LdpStableHalfLaw a μL ∧ SymmetricStableProcessLaw (2 / 3) a νL ∧
      SdpStableHalfLaw b μS ∧ SymmetricStableProcessLaw (4 / 3) b νS ∧
      Tendsto identifiedLDPScalingLaw atTop (𝓝 ((probabilityProduct μL νL).map wholeLineGlueZero)) ∧
      Tendsto identifiedSDPScalingLaw atTop
        (𝓝 ((probabilityProduct μS νS).map wholeLineGlueZero)) := by sorry
/-- **Theorem 1.7.** For longest (first half) and shortest paths (second half), the increments
`X(k) - X(k-1)` of the Busemann function are independent, have one common law for `k ≥ 1` and one
for `k ≤ 0`, are at most `-1` (longest) or at least `-1` (shortest) for all `k ≥ 1` almost surely,
and have a symmetric law for `k ≤ 0`. -/
theorem thm_1_7 :
    ((∀ᵐ W ∂wholePlaneIIDCodeMeasure, identifiedLDPWitness W (identifiedLDPBusemann W)) ∧
      iIndepFun (fun k W => identifiedLDPBusemann W k - identifiedLDPBusemann W (k - 1))
        wholePlaneIIDCodeMeasure ∧
      (∀ k : ℤ, 1 ≤ k → IdentDistrib
        (fun W => identifiedLDPBusemann W k - identifiedLDPBusemann W (k - 1))
        (fun W => identifiedLDPBusemann W 1 - identifiedLDPBusemann W (1 - 1))
        wholePlaneIIDCodeMeasure wholePlaneIIDCodeMeasure) ∧
      (∀ k : ℤ, k ≤ 0 → IdentDistrib
        (fun W => identifiedLDPBusemann W k - identifiedLDPBusemann W (k - 1))
        (fun W => identifiedLDPBusemann W 0 - identifiedLDPBusemann W (0 - 1))
        wholePlaneIIDCodeMeasure wholePlaneIIDCodeMeasure) ∧
      (∀ᵐ W ∂wholePlaneIIDCodeMeasure, ∀ k : ℤ, 1 ≤ k →
        identifiedLDPBusemann W k - identifiedLDPBusemann W (k - 1) ≤ -1) ∧
      (∀ k : ℤ, k ≤ 0 → IdentDistrib
        (fun W => identifiedLDPBusemann W k - identifiedLDPBusemann W (k - 1))
        (fun W => identifiedLDPBusemann W (k - 1) - identifiedLDPBusemann W k)
        wholePlaneIIDCodeMeasure wholePlaneIIDCodeMeasure)) ∧
    ((∀ᵐ W ∂wholePlaneIIDCodeMeasure, identifiedSDPWitness W (identifiedSDPBusemann W)) ∧
      iIndepFun (fun k W => identifiedSDPBusemann W k - identifiedSDPBusemann W (k - 1))
        wholePlaneIIDCodeMeasure ∧
      (∀ k : ℤ, 1 ≤ k → IdentDistrib
        (fun W => identifiedSDPBusemann W k - identifiedSDPBusemann W (k - 1))
        (fun W => identifiedSDPBusemann W 1 - identifiedSDPBusemann W (1 - 1))
        wholePlaneIIDCodeMeasure wholePlaneIIDCodeMeasure) ∧
      (∀ k : ℤ, k ≤ 0 → IdentDistrib
        (fun W => identifiedSDPBusemann W k - identifiedSDPBusemann W (k - 1))
        (fun W => identifiedSDPBusemann W 0 - identifiedSDPBusemann W (0 - 1))
        wholePlaneIIDCodeMeasure wholePlaneIIDCodeMeasure) ∧
      (∀ᵐ W ∂wholePlaneIIDCodeMeasure, ∀ k : ℤ, 1 ≤ k →
        -1 ≤ identifiedSDPBusemann W k - identifiedSDPBusemann W (k - 1)) ∧
      (∀ k : ℤ, k ≤ 0 → IdentDistrib
        (fun W => identifiedSDPBusemann W k - identifiedSDPBusemann W (k - 1))
        (fun W => identifiedSDPBusemann W (k - 1) - identifiedSDPBusemann W k)
        wholePlaneIIDCodeMeasure wholePlaneIIDCodeMeasure)) := by sorry
/-- **Theorem 1.8.** For longest paths, `P(X(1) - X(0) ≤ -x) = c x ^ (-2/3) + o(x ^ (-2/3))` and
`P(|X(0) - X(-1)| ≥ x) = 2c x ^ (-2/3) + o(x ^ (-2/3))` for some `c > 0`. For shortest paths, the
same holds with `P(X(1) - X(0) ≥ x)` in the first line and with exponent `-4/3` in both, and every
increment is integrable with mean 0. -/
theorem thm_1_8 :
    ((∀ᵐ W ∂wholePlaneIIDCodeMeasure, identifiedLDPWitness W (identifiedLDPBusemann W)) ∧
      ∃ c : ℝ, 0 < c ∧
        ((fun x : ℝ => wholePlaneIIDCodeMeasure.real
            {W | ((identifiedLDPBusemann W 1 - identifiedLDPBusemann W 0 : ℤ) : ℝ) ≤ -x} -
              c * x ^ (-(2 / 3 : ℝ))) =o[atTop] (fun x : ℝ => x ^ (-(2 / 3 : ℝ)))) ∧
        ((fun x : ℝ => wholePlaneIIDCodeMeasure.real
            {W | x ≤ |((identifiedLDPBusemann W 0 - identifiedLDPBusemann W (-1) : ℤ) : ℝ)|} -
              2 * c * x ^ (-(2 / 3 : ℝ))) =o[atTop] (fun x : ℝ => x ^ (-(2 / 3 : ℝ))))) ∧
    ((∀ᵐ W ∂wholePlaneIIDCodeMeasure, identifiedSDPWitness W (identifiedSDPBusemann W)) ∧
      (∃ c : ℝ, 0 < c ∧
        ((fun x : ℝ => wholePlaneIIDCodeMeasure.real
            {W | x ≤ ((identifiedSDPBusemann W 1 - identifiedSDPBusemann W 0 : ℤ) : ℝ)} -
              c * x ^ (-(4 / 3 : ℝ))) =o[atTop] (fun x : ℝ => x ^ (-(4 / 3 : ℝ)))) ∧
        ((fun x : ℝ => wholePlaneIIDCodeMeasure.real
            {W | x ≤ |((identifiedSDPBusemann W 0 - identifiedSDPBusemann W (-1) : ℤ) : ℝ)|} -
              2 * c * x ^ (-(4 / 3 : ℝ))) =o[atTop] (fun x : ℝ => x ^ (-(4 / 3 : ℝ))))) ∧
      ∀ k : ℤ, Integrable (fun W => ((identifiedSDPBusemann W k -
          identifiedSDPBusemann W (k - 1) : ℤ) : ℝ)) wholePlaneIIDCodeMeasure ∧
        (∫ W, ((identifiedSDPBusemann W k - identifiedSDPBusemann W (k - 1) : ℤ) : ℝ)
          ∂wholePlaneIIDCodeMeasure) = 0) := by sorry
end DLQG1.Palomar
