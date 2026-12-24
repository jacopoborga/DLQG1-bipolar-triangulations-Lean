/-
Copyright (c) 2026 DirectedDistances contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.Rotate
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Directed distances in finite bipolar-oriented triangulations

Theorems 1.11, 1.12 and 1.13 of Borga and Gwynne, *Directed distances in bipolar-oriented
triangulations: exact exponents and scaling limits*, arXiv:2510.26123v2.

* `thm_1_11`: in a Boltzmann bipolar-oriented triangulation with right boundary length `r`, longest
  directed paths from source to sink have length of order `r ^ (3/2)`, shortest ones have length at
  most of order `r ^ (3/4)`, and some right boundary vertex is at shortest-path distance at least of
  order `r ^ (3/4)` from the source.
* `thm_1_12`: the longest directed path in an `n`-step cell of the uniform infinite bipolar-oriented
  triangulation (UIBOT) has length of order `n ^ (3/4)`.
* `thm_1_13`: in such a cell, each lower boundary vertex is joined to some upper boundary vertex,
  and each upper boundary vertex is reached from some lower one, by a directed path of length at
  most of order `n ^ (3/8)`. Some lower boundary vertex to the right of the root edge is at
  shortest-path distance at least of that order from the start of the root edge.

Each theorem has one constant `A` for each error probability `δ`, valid for all sizes. The other
`sorry`s are facts showing that the definitions make sense. All of them are proved in the Solution.

A planar map is given by its darts. A dart is an edge with one of its two ends.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators

namespace DirectedDistances
open Quiver
universe u v
variable {V : Type u} [Quiver.{v} V]
/-- `SDP(a,b)` of Definition 1.2 in a directed graph: the least length of a directed path from `a`
to `b`, and `∞` if there is none. -/
def sdp (a b : V) : ℕ∞ :=
  ⨅ p : Path a b, (p.length : ℕ∞)
/-- The lengths of all directed paths from `a` to `b`. -/
def pathLengths (a b : V) : Set ℕ := Set.range (fun p : Path a b => p.length)
end DirectedDistances

/-! ## Maps with boundary and the Boltzmann distribution (Theorem 1.11) -/

namespace DirectedDistances.PlanarMap
/-- A finite map given by its set `D` of darts: `edgeInv` sends a dart to the other end of its edge,
and `rot` sends it to the next dart counterclockwise around its vertex. -/
structure CombinatorialMap (D : Type*) [Fintype D] [DecidableEq D] where
  edgeInv : Equiv.Perm D
  edgeInv_invol : ∀ d, edgeInv (edgeInv d) = d
  edgeInv_ne : ∀ d, edgeInv d ≠ d
  rot : Equiv.Perm D
namespace CombinatorialMap
variable {D : Type*} [Fintype D] [DecidableEq D]
/-- The next dart along the boundary of the face to the left of a dart. -/
def faceSucc (M : CombinatorialMap D) : Equiv.Perm D :=
  M.rot⁻¹ * M.edgeInv
/-- The darts `d` and `outer` have the same face on their left. -/
def IsOuter (M : CombinatorialMap D) (outer d : D) : Prop :=
  Equiv.Perm.SameCycle M.faceSucc outer d
/-- The vertices: each one is the set of darts around it, a cycle of `rot`. -/
abbrev VertexQuotient (M : CombinatorialMap D) :=
  Quotient (Equiv.Perm.SameCycle.setoid M.rot)
/-- The edges: pairs of opposite darts. Parallel edges stay distinct. -/
abbrev EdgeQuotient (M : CombinatorialMap D) :=
  Quotient (Equiv.Perm.SameCycle.setoid M.edgeInv)
/-- The faces, including the external one: cycles of `faceSucc`. -/
abbrev FaceQuotient (M : CombinatorialMap D) :=
  Quotient (Equiv.Perm.SameCycle.setoid M.faceSucc)
/-- The number of vertices. -/
def numVertices (M : CombinatorialMap D) : ℕ := by
  classical
  exact Fintype.card (VertexQuotient M)
/-- The number of edges. -/
def numEdges (M : CombinatorialMap D) : ℕ := by
  classical
  exact Fintype.card (EdgeQuotient M)
/-- The number of faces, including the external one. -/
def numFaces (M : CombinatorialMap D) : ℕ := by
  classical
  exact Fintype.card (FaceQuotient M)
/-- The map is connected: any dart is reached from any other by moving around vertices and along
edges. -/
def IsConnected (M : CombinatorialMap D) : Prop :=
  ∀ d e, Relation.ReflTransGen
    (fun x y : D => y = M.rot x ∨ y = M.rot.symm x ∨
      y = M.edgeInv x ∨ y = M.edgeInv.symm x) d e
/-- The Euler characteristic: vertices minus edges plus faces. -/
def eulerChar (M : CombinatorialMap D) : ℤ :=
  (M.numVertices : ℤ) - M.numEdges + M.numFaces
/-- The map is planar: connected with Euler characteristic 2. -/
def IsPlanar (M : CombinatorialMap D) : Prop :=
  M.IsConnected ∧ M.eulerChar = 2
end CombinatorialMap
/-- A directed map with missing edges (Definition 3.1). `missing` marks the darts of missing edges,
`tail` the darts at the initial vertex of a non-missing edge, and `outer` is a dart with the
external face on its left. Missing edges are on the boundary of the external face. -/
structure DirectedMapWithMissing (D : Type*) [Fintype D] [DecidableEq D]
    extends CombinatorialMap D where
  missing : D → Prop
  missing_edgeInv : ∀ d, missing d ↔ missing (edgeInv d)
  tail : D → Prop
  tail_iff : ∀ d, ¬ missing d → (tail d ↔ ¬ tail (edgeInv d))
  tail_missing : ∀ d, missing d → ¬ tail d
  outer : D
  missing_outer : ∀ d, missing d →
    CombinatorialMap.IsOuter toCombinatorialMap outer d ∨
      CombinatorialMap.IsOuter toCombinatorialMap outer (edgeInv d)
namespace DirectedMapWithMissing
variable {D : Type*} [Fintype D] [DecidableEq D]
/-- The dart `d` has the external face on its left. -/
def IsOuter (M : DirectedMapWithMissing D) (d : D) : Prop :=
  CombinatorialMap.IsOuter M.toCombinatorialMap M.outer d
/-- Some non-missing edge is directed from `v` to `w`. -/
def directedStep (M : DirectedMapWithMissing D)
    (v w : CombinatorialMap.VertexQuotient M.toCombinatorialMap) : Prop :=
  ∃ d, ¬ M.missing d ∧ M.tail d ∧
    Quotient.mk (Equiv.Perm.SameCycle.setoid M.rot) d = v ∧
    Quotient.mk (Equiv.Perm.SameCycle.setoid M.rot) (M.edgeInv d) = w
/-- The orientation is acyclic: no directed path returns to its starting vertex. -/
def IsAcyclic (M : DirectedMapWithMissing D) : Prop :=
  ∀ v : CombinatorialMap.VertexQuotient M.toCombinatorialMap,
    ¬ Relation.TransGen (directedStep M) v v
/-- The upper-left boundary (Definition 3.2): non-missing edges with the external face on their
left, given by the darts at their initial vertices. -/
def ulDarts (M : DirectedMapWithMissing D) : Set D :=
  {d | ¬ M.missing d ∧ M.tail d ∧ M.IsOuter d}
/-- The lower-right boundary (Definition 3.2): non-missing edges with the external face on their
right, given by the darts at their terminal vertices. -/
def lrDarts (M : DirectedMapWithMissing D) : Set D :=
  {d | ¬ M.missing d ∧ ¬ M.tail d ∧ M.IsOuter d}
end DirectedMapWithMissing
open Equiv List
section BoundaryPrimitives
variable {D : Type*} [Fintype D] [DecidableEq D]
/-- A nonempty list of darts without repetition. -/
structure NonemptyWord (D : Type*) where
  letters : List D
  nonempty : letters ≠ []
  nodup : letters.Nodup
/-- `B` lists the darts with the external face on their left, in the cyclic order of that face. -/
def IsOuterCycle (M : DirectedMapWithMissing D) (B : NonemptyWord D) : Prop :=
  (∀ d ∈ B.letters, M.IsOuter d) ∧
  (∀ d, M.IsOuter d → d ∈ B.letters) ∧
  (∀ d ∈ B.letters,
    M.toCombinatorialMap.faceSucc d = B.letters.formPerm d)
/-- The list `xs` contains exactly the elements of `s`. -/
def EnumeratesSet (xs : List D) (s : Set D) : Prop :=
  ∀ d, d ∈ xs ↔ d ∈ s
/-- All darts of the list belong to missing edges. -/
def MissingRun (M : DirectedMapWithMissing D) (xs : List D) : Prop :=
  ∀ d ∈ xs, M.missing d
/-- The external boundary consists of the upper-left, upper-right, lower-right and lower-left
boundaries of Definition 3.2, in this cyclic order. The second and the last consist of missing
edges. -/
def FourArcsWitness (M : DirectedMapWithMissing D) (B : NonemptyWord D)
    (ul ur lr ll : List D) : Prop :=
  IsOuterCycle M B ∧
  B.letters ~r (ul ++ ur ++ lr ++ ll) ∧
  EnumeratesSet ul M.ulDarts ∧
  EnumeratesSet lr M.lrDarts ∧
  MissingRun M ur ∧
  MissingRun M ll
/-- The vertices of a directed map. -/
abbrev MapVertex (M : DirectedMapWithMissing D) :=
  CombinatorialMap.VertexQuotient M.toCombinatorialMap
/-- The vertex at which the dart `d` is based. -/
def dartTailVertex (M : DirectedMapWithMissing D) (d : D) : MapVertex M :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid M.toCombinatorialMap.rot) d
/-- The vertex at the other end of the edge of `d`. -/
def dartHeadVertex (M : DirectedMapWithMissing D) (d : D) : MapVertex M :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid M.toCombinatorialMap.rot)
    (M.toCombinatorialMap.edgeInv d)
section
variable (M : DirectedMapWithMissing D) (n : ℕ) (darts : List D) (vertices : List (MapVertex M))
/-- A path with `n` darts and `n + 1` vertices has a vertex number 0. -/
theorem SimpleDirectedDartPath._proof_2 (hd : darts.length = n)
    (hv : vertices.length = n + 1) : 0 < vertices.length := by sorry
/-- A path with `n + 1` vertices has a vertex number `n`, counted from 0. -/
theorem SimpleDirectedDartPath._proof_4 (M : DirectedMapWithMissing D) (n : ℕ) (_ : List D)
    (vertices : List (MapVertex M)) (hv : vertices.length = n + 1) :
    n < vertices.length := by sorry
/-- The `i`-th dart of the path starts at a vertex that exists, number `i`. -/
theorem SimpleDirectedDartPath._proof_6 (hd : darts.length = n) (hv : vertices.length = n + 1)
    (i : Fin darts.length) : i.val < vertices.length := by sorry
/-- The `i`-th dart of the path ends at a vertex that exists, number `i + 1`. -/
theorem SimpleDirectedDartPath._proof_8 (hd : darts.length = n) (hv : vertices.length = n + 1)
    (i : Fin darts.length) : i.val + 1 < vertices.length := by sorry
end
/-- A directed path with `n` edges from `s` to `t` that visits no vertex twice, given by its
successive darts and vertices. -/
structure SimpleDirectedDartPath (M : DirectedMapWithMissing D)
    (s t : MapVertex M) (n : ℕ) where
  darts : List D
  vertices : List (MapVertex M)
  darts_length : darts.length = n
  vertices_length : vertices.length = n + 1
  vertices_nodup : vertices.Nodup
  start_vertex : vertices.get ⟨0, SimpleDirectedDartPath._proof_2 M n darts vertices
    darts_length vertices_length⟩ = s
  end_vertex : vertices.get ⟨n, SimpleDirectedDartPath._proof_4 M n darts vertices
    vertices_length⟩ = t
  edge_step : ∀ i : Fin darts.length,
    ¬ M.missing (darts.get i) ∧ M.tail (darts.get i) ∧
      vertices.get ⟨i.val, SimpleDirectedDartPath._proof_6 M n darts vertices
        darts_length vertices_length i⟩ = dartTailVertex M (darts.get i) ∧
      vertices.get ⟨i.val + 1, SimpleDirectedDartPath._proof_8 M n darts vertices
        darts_length vertices_length i⟩ = dartHeadVertex M (darts.get i)
/-- A bipolar-oriented triangulation with `ℓ` left and `r` right boundary edges (Definitions 1.1 and
1.9): a planar map without missing edges, with an acyclic orientation, exactly one source and one
sink, and inner faces of degree three. The left and right boundaries are directed paths from the
source to the sink, and together they bound the external face. -/
structure BipolarTriangulationWithBoundaryBase (D : Type*) [Fintype D]
    [DecidableEq D] (ℓ r : ℕ) where
  map : DirectedMapWithMissing D
  noMissingDarts : ∀ d, ¬ map.missing d
  planar : map.toCombinatorialMap.IsPlanar
  innerFacesDegreeThree : ∀ d, ¬ map.IsOuter d →
    map.toCombinatorialMap.faceSucc
        (map.toCombinatorialMap.faceSucc (map.toCombinatorialMap.faceSucc d)) = d ∧
      map.toCombinatorialMap.faceSucc d ≠ d ∧
      map.toCombinatorialMap.faceSucc (map.toCombinatorialMap.faceSucc d) ≠ d
  acyclic : map.IsAcyclic
  source : MapVertex map
  sink : MapVertex map
  isSource : ¬ ∃ u, map.directedStep u source
  source_unique : ∀ v, (¬ ∃ u, map.directedStep u v) → v = source
  isSink : ¬ ∃ w, map.directedStep sink w
  sink_unique : ∀ v, (¬ ∃ w, map.directedStep v w) → v = sink
  left_length_pos : 1 ≤ ℓ
  right_length_pos : 1 ≤ r
  outerWord : NonemptyWord D
  leftPath : SimpleDirectedDartPath map source sink ℓ
  rightPath : SimpleDirectedDartPath map source sink r
  outerSplit : FourArcsWitness map outerWord leftPath.darts []
    (rightPath.darts.reverse.map map.toCombinatorialMap.edgeInv) []
end BoundaryPrimitives
section BoundaryIsomorphisms
variable {D D' : Type*} [Fintype D] [DecidableEq D]
  [Fintype D'] [DecidableEq D'] {ℓ r : ℕ}
/-- An isomorphism of bipolar-oriented triangulations: a bijection of darts that preserves the
rotation, the edges and their directions, the external face, the source, the sink and the two
boundary paths. -/
structure BipolarBoundaryBaseIso
    (B : BipolarTriangulationWithBoundaryBase D ℓ r)
    (B' : BipolarTriangulationWithBoundaryBase D' ℓ r) where
  toEquiv : D ≃ D'
  rot_comm : ∀ d,
    toEquiv (B.map.toCombinatorialMap.rot d) =
      B'.map.toCombinatorialMap.rot (toEquiv d)
  edgeInv_comm : ∀ d,
    toEquiv (B.map.toCombinatorialMap.edgeInv d) =
      B'.map.toCombinatorialMap.edgeInv (toEquiv d)
  missing_iff : ∀ d, B'.map.missing (toEquiv d) ↔ B.map.missing d
  tail_iff : ∀ d, B'.map.tail (toEquiv d) ↔ B.map.tail d
  outer_iff : ∀ d, B'.map.IsOuter (toEquiv d) ↔ B.map.IsOuter d
  source_map : ∀ d, (dartTailVertex B.map d = B.source) ↔
    (dartTailVertex B'.map (toEquiv d) = B'.source)
  sink_map : ∀ d, (dartTailVertex B.map d = B.sink) ↔
    (dartTailVertex B'.map (toEquiv d) = B'.sink)
  leftDarts : B.leftPath.darts.map toEquiv = B'.leftPath.darts
  rightDarts : B.rightPath.darts.map toEquiv = B'.rightPath.darts
end BoundaryIsomorphisms
/-- A bipolar-oriented triangulation with `ℓ` left boundary edges, `r` right boundary edges and `n`
edges in total, with numbered darts. -/
structure KMSWMapRep (ℓ r n : ℕ) where
  dartCount : ℕ
  B : BipolarTriangulationWithBoundaryBase (Fin dartCount) ℓ r
  edges : B.map.toCombinatorialMap.numEdges = n
namespace KMSWMapRep
/-- Being isomorphic is an equivalence relation. -/
theorem isoSetoid._proof_1 (ℓ r n : ℕ) :
    Equivalence fun R R' : KMSWMapRep ℓ r n =>
      Nonempty (BipolarBoundaryBaseIso R.B R'.B) := by sorry
/-- The equivalence relation "isomorphic as bipolar-oriented triangulations". -/
def isoSetoid (ℓ r n : ℕ) : Setoid (KMSWMapRep ℓ r n) where
  r R R' := Nonempty (BipolarBoundaryBaseIso R.B R'.B)
  iseqv := isoSetoid._proof_1 ℓ r n
end KMSWMapRep
/-- Bipolar-oriented triangulations with `ℓ` left boundary edges, `r` right boundary edges and `n`
edges, up to isomorphism. -/
def KMSWMapIsoClass (ℓ r n : ℕ) :=
  Quotient (KMSWMapRep.isoSetoid ℓ r n)
section GeneralLDP
variable {D : Type*} [Fintype D] [DecidableEq D] {ℓ r : ℕ}
/-- The lengths of the directed paths from the source to the sink that visit no vertex twice. As the
orientation is acyclic, these are all directed paths from the source to the sink. -/
def sourceSinkPathLengthsBase
    (B : BipolarTriangulationWithBoundaryBase D ℓ r) : Finset ℕ := by
  classical
  exact (Finset.range B.map.toCombinatorialMap.numVertices).filter fun n =>
    ∃ _P : SimpleDirectedDartPath B.map B.source B.sink n, True
/-- There is a directed path from the source to the sink. -/
theorem sourceSinkPathLengthsBase_nonempty
    (B : BipolarTriangulationWithBoundaryBase D ℓ r) :
    (sourceSinkPathLengthsBase B).Nonempty := by sorry
/-- `LDP(Source, Sink)` of Definition 1.2: the greatest length of a directed path from the source to
the sink. -/
def ldpLengthBase
    (B : BipolarTriangulationWithBoundaryBase D ℓ r) : ℕ :=
  (sourceSinkPathLengthsBase B).max' (sourceSinkPathLengthsBase_nonempty B)
end GeneralLDP
/-- Bipolar-oriented triangulations with `ℓ` left and `r` right boundary edges and any number of
edges. -/
def BoltzmannSpace (ℓ r : ℕ) :=
  Σ n : ℕ, KMSWMapIsoClass ℓ r n
/-- Every set of such triangulations is measurable. -/
instance (ℓ r : ℕ) : MeasurableSpace (BoltzmannSpace ℓ r) := ⊤
/-- The Boltzmann weight `3 ^ (-n)` of a triangulation with `n` edges (Definition 1.10). -/
def boltzmannWeight {ℓ r : ℕ}
    (ω : BoltzmannSpace ℓ r) : ℝ≥0∞ :=
  (1 / 3 : ℝ≥0∞) ^ ω.1
end DirectedDistances.PlanarMap

namespace DirectedDistances.KMSW
open DirectedDistances.PlanarMap
/-- Bipolar-oriented triangulations with `r` right boundary edges and any left boundary length. -/
def AllBoltzmannSpace (r : ℕ) :=
  Σ ell : ℕ, BoltzmannSpace ell r
/-- Every set of such triangulations is measurable. -/
instance (r : ℕ) : MeasurableSpace (AllBoltzmannSpace r) := ⊤
/-- The Boltzmann weight `3 ^ (-n)` of such a triangulation. -/
def allBoltzmannWeight {r : ℕ}
    (q : AllBoltzmannSpace r) : ENNReal := boltzmannWeight q.2
/-- The same triangulations with a marked left boundary vertex: a triangulation with `ℓ` left
boundary edges has `ℓ + 1` possible marks. -/
def RightVertexMarkedBoltzmannSpace (r : ℕ) :=
  Σ q : AllBoltzmannSpace r, Fin (q.1 + 1)
/-- Every set of marked triangulations is measurable. -/
instance (r : ℕ) :
    MeasurableSpace (RightVertexMarkedBoltzmannSpace r) := ⊤
/-- The weight `3 ^ (-n)` of a marked triangulation with `n` edges, whatever the mark. -/
def rightVertexMarkedWeight {r : ℕ}
    (p : RightVertexMarkedBoltzmannSpace r) : ENNReal :=
  allBoltzmannWeight p.1
/-- The total weight of all marked triangulations with `r` right boundary edges. -/
def rightVertexMarkedPartition (r : ℕ) : ENNReal :=
  ∑' p : RightVertexMarkedBoltzmannSpace r, rightVertexMarkedWeight p
/-- The Boltzmann distribution on bipolar-oriented triangulations with right boundary length `r` and
a marked left boundary vertex (Definition 1.10): the weights divided by their total. -/
def rightVertexMarkedBoltzmannLaw (r : ℕ) :
    Measure (RightVertexMarkedBoltzmannSpace r) :=
  (rightVertexMarkedPartition r)⁻¹ •
    Measure.sum (fun p : RightVertexMarkedBoltzmannSpace r =>
      rightVertexMarkedWeight p • Measure.dirac p)
end DirectedDistances.KMSW

namespace DirectedDistances.PaperProofs.Section7
open Quiver
open DirectedDistances.KMSW DirectedDistances.PlanarMap
/-- The directed graph of a map: one arrow for each non-missing edge, from its initial to its
terminal vertex. -/
instance presentDartQuiver {D : Type*} [Fintype D] [DecidableEq D]
    (M : DirectedMapWithMissing D) : Quiver (MapVertex M) where
  Hom v w :=
    {d : D // ¬ M.missing d ∧ M.tail d ∧
      dartTailVertex M d = v ∧ dartHeadVertex M d = w}
/-- `SDP(v,w)` of Definition 1.2 in the map `M`. -/
def presentDartSDP {D : Type*} [Fintype D]
    [DecidableEq D] (M : DirectedMapWithMissing D) (v w : MapVertex M) : ℕ∞ := by
  exact DirectedDistances.sdp v w
/-- The right boundary of a marked triangulation with right boundary length `r` has a vertex number
`i` for every `i ≤ r`, counted from 0. -/
theorem rightBoundaryVertex._proof_2 {r : ℕ} (q : RightVertexMarkedBoltzmannSpace r)
    (i : Fin (r + 1)) : i.val < q.1.2.2.out.B.rightPath.vertices.length := by sorry
/-- The `i`-th vertex on the right boundary of a marked triangulation, counted from 0 at the
source. -/
def rightBoundaryVertex {r : ℕ}
    (q : RightVertexMarkedBoltzmannSpace r) (i : Fin (r + 1)) :
    MapVertex q.1.2.2.out.B.map :=
  q.1.2.2.out.B.rightPath.vertices.get ⟨i.val, rightBoundaryVertex._proof_2 q i⟩
end DirectedDistances.PaperProofs.Section7

/-! ## Cells of the UIBOT (Theorems 1.12 and 1.13)

The cell `M_{0,n}` is the map built by the first `n` steps of the KMSW procedure (Definition 3.3)
from a walk with independent uniform steps. The steps are coded by 0, 1 and 2. -/

namespace DirectedDistances.KMSW
/-- The three increments of a KMSW walk (Definition 3.3): `down` is (1,-1), `left` is (-1,0) and
`up` is (0,1). -/
inductive Step
  | down
  | left
  | up
  deriving DecidableEq
end DirectedDistances.KMSW
namespace DirectedDistances.RandomWalk
/-- The walk increment coded by c: 0 is (-1,0), 1 is (0,1) and 2 is (1,-1). -/
def lazyTwoDimensionalStep (c : Fin 3) : ℤ × ℤ :=
  ((c : ℤ) - 1, if c = 0 then 0 else if c = 1 then 1 else -1)
end DirectedDistances.RandomWalk
namespace DirectedDistances.KMSW
open scoped BigOperators
/-- A map m_n of the KMSW procedure (Definition 3.3), with numbered vertices and edges.
`nextVertex`, `nextEdge`: how many there are; `west`, `east`: the two ends of an edge; `present`:
false for missing edges; `triangles`: old active, new active and third edge of each triangle;
`active`: the active edge λ_n; `UL`, `UR`, `LL`, `LR`: the upper-left, upper-right, lower-left and
lower-right boundaries (Definition 3.2), from west to east. -/
structure State where
  nextVertex : ℕ
  nextEdge : ℕ
  west : ℕ → ℕ
  east : ℕ → ℕ
  present : ℕ → Bool
  triangles : List (ℕ × ℕ × ℕ)
  active : ℕ
  UL : List ℕ
  UR : List ℕ
  LL : List ℕ
  LR : List ℕ
/-- The initial map m_0: a single edge λ_0 (edge 0) directed from vertex 0 to vertex 1. -/
def kmswInit : State where
  nextVertex := 2
  nextEdge := 1
  west := fun _ => 0
  east := fun _ => 1
  present := fun _ => true
  triangles := []
  active := 0
  UL := [0]
  UR := []
  LL := []
  LR := [0]
/-- Adds an edge with west end a and east end b; it is a missing edge if p is false. -/
def State.addEdge (s : State) (a b : ℕ) (p : Bool) : State :=
  { s with
    nextEdge := s.nextEdge + 1
    west := fun e => if e = s.nextEdge then a else s.west e
    east := fun e => if e = s.nextEdge then b else s.east e
    present := fun e => if e = s.nextEdge then p else s.present e }
/-- The number of codes, 3, is not 0. -/
theorem kmswCodeStep._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) ((2 : ℕ) + 1) := by sorry
section
attribute [local instance 1000000] kmswCodeStep._proof_1
/-- The increment coded by c: 0 is left, 1 is up and 2 is down. -/
def kmswCodeStep (c : Fin 3) : Step :=
  if c = 0 then .left else if c = 1 then .up else .down
end
/-- One step of the KMSW procedure (Definition 3.3). A down step makes the first upper-right missing
edge active, or adds a new active edge at the end of the old one. Left and up steps add a triangle
with a new active edge; its third edge is new and missing, except in a left step that can use the
next upper-left edge. -/
def kmswStepOfStep (s : State) : Step → State
  | .down =>
    match s.UR with
    | e :: es =>
      { s with
        present := fun f => if f = e then true else s.present f
        active := e
        UL := s.UL ++ [e]
        UR := es }
    | [] =>
      let t := s.addEdge (s.east s.active) s.nextVertex true
      { t with
        nextVertex := s.nextVertex + 1
        active := s.nextEdge
        UL := s.UL ++ [s.nextEdge]
        LR := s.LR ++ [s.nextEdge] }
  | .left =>
    match s.UL.dropLast.reverse with
    | e :: es =>
      let t := s.addEdge (s.west e) (s.east s.active) true
      { t with
        active := s.nextEdge
        triangles := s.triangles ++ [(s.active, s.nextEdge, e)]
        UL := es.reverse ++ [s.nextEdge] }
    | [] =>
      let t := s.addEdge s.nextVertex (s.east s.active) true
      let u := t.addEdge s.nextVertex (s.west s.active) false
      { u with
        nextVertex := s.nextVertex + 1
        active := s.nextEdge
        triangles := s.triangles ++ [(s.active, s.nextEdge, s.nextEdge + 1)]
        UL := [s.nextEdge]
        LL := (s.nextEdge + 1) :: s.LL }
  | .up =>
    let t := s.addEdge (s.west s.active) s.nextVertex true
    let u := t.addEdge s.nextVertex (s.east s.active) false
    { u with
      nextVertex := s.nextVertex + 1
      active := s.nextEdge
      triangles := s.triangles ++ [(s.active, s.nextEdge, s.nextEdge + 1)]
      UL := s.UL.dropLast ++ [s.nextEdge]
      UR := (s.nextEdge + 1) :: s.UR }
/-- One KMSW step, with the increment given by its code c. -/
def kmswStep (s : State) (c : Fin 3) : State :=
  kmswStepOfStep s (kmswCodeStep c)
/-- The map m_n built by the first n KMSW steps of the walk with increment codes w. -/
def kmswStage (w : ℕ → Fin 3) : ℕ → State
  | 0 => kmswInit
  | n + 1 => kmswStep (kmswStage w n) (w n)
end DirectedDistances.KMSW

namespace DirectedDistances.Probability
open MeasureTheory ProbabilityTheory
open Finset Preorder
open scoped ENNReal Classical
variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
/-- The kernel κ of a Markov chain, as a function of the whole past up to time n; only the state at
time n matters. -/
def markovHistoryKernel (κ : Kernel S S) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → S) S where
  toFun p := κ (p ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
  measurable' := measurable_of_countable _
/-- This kernel gives probability measures. -/
instance (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (markovHistoryKernel κ n) where
  isProbabilityMeasure p := by
    change IsProbabilityMeasure (κ (p ⟨n, Finset.mem_Iic.mpr le_rfl⟩))
    infer_instance
/-- The law of the Markov chain with kernel κ started from s. -/
def markovTrajectory (κ : Kernel S S) [IsMarkovKernel κ]
    (s : S) : Measure (ℕ → S) :=
  Kernel.traj (X := fun _ => S) (markovHistoryKernel κ) 0 (fun _ => s)
end DirectedDistances.Probability

namespace DirectedDistances.RandomWalk
open MeasureTheory ProbabilityTheory
open scoped BigOperators
/-- The uniform law on the three increment codes. -/
def uniformCodeMeasure : Measure (Fin 3) :=
  Measure.uniformOfFinset Finset.univ
/-- The uniform law on codes is a probability measure. -/
instance instIsProbabilityMeasureFinOfNatNatUniformCodeMeasure :
    IsProbabilityMeasure uniformCodeMeasure := by sorry
/-- The number of codes, 3, is not 0. -/
theorem iidCodeMeasure._proof_4 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) ((2 : ℕ) + 1) := by sorry
section
attribute [local instance 1000000] iidCodeMeasure._proof_4
/-- The law of a sequence of codes that are independent and uniform from index 1 on; the code at
index 0 is not used. -/
def iidCodeMeasure : Measure (ℕ → Fin 3) :=
  DirectedDistances.Probability.markovTrajectory (Kernel.const (Fin 3) uniformCodeMeasure) 0
end
end DirectedDistances.RandomWalk

namespace DirectedDistances.KMSW
open Quiver
/-- A vertex, with number `id`, of the map `m_n` built from the codes `w`, seen in the directed
graph of its non-missing edges. -/
structure StagePresentVertex (w : ℕ → Fin 3) (n : ℕ) where
  id : ℕ
  deriving DecidableEq
/-- The directed graph of the map `m_n`: one arrow, from west end to east end, for each non-missing
edge. Parallel edges stay distinct. -/
instance stagePresentQuiver (w : ℕ → Fin 3) (n : ℕ) :
    Quiver (StagePresentVertex w n) where
  Hom u v := {e : ℕ // e < (kmswStage w n).nextEdge ∧
    (kmswStage w n).present e = true ∧
    (kmswStage w n).west e = u.id ∧ (kmswStage w n).east e = v.id}
/-- `LDP(a,b)` of Definition 1.2 in a finite acyclic map: the greatest length of a directed path
from `a` to `b`, and `-∞` (`⊥`) if there is none. -/
def ldpSup {V : Type*} [Quiver V] (a b : V) : WithBot ℕ :=
  sSup ((fun n : ℕ => (n : WithBot ℕ)) '' pathLengths a b)
end DirectedDistances.KMSW
namespace DirectedDistances.KMSW
open scoped BigOperators Classical
/-- The first coordinate L(n) of the walk with increment codes w, started from 0. -/
def L (w : ℕ → Fin 3) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (RandomWalk.lazyTwoDimensionalStep (w i)).1
/-- The second coordinate R(n) of the walk with increment codes w, started from 0. -/
def R (w : ℕ → Fin 3) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (RandomWalk.lazyTwoDimensionalStep (w i)).2
/-- The active edge λ_m of the map m_m. -/
def act (w : ℕ → Fin 3) (m : ℕ) : ℕ := (kmswStage w m).active
/-- The west end of edge e (its initial vertex, if e is not missing), read off m_e, which already
contains e. -/
def edgeWest (w : ℕ → Fin 3) (e : ℕ) : ℕ := (kmswStage w e).west e
/-- The initial vertex of the active edge λ_n. -/
def activeInitial (w : ℕ → Fin 3) (n : ℕ) : ℕ := edgeWest w (act w n)
/-- The walk reaches every level that marks a boundary vertex: R hits -k for all k ≥ 1, and L hits k
for all k ≤ -1. This holds almost surely. -/
structure BoundaryHitWitnesses (w : ℕ → Fin 3) : Prop where
  rightHit : ∀ k : ℤ, 1 ≤ k → ∃ n, R w n = -k
  leftHit : ∀ k : ℤ, k ≤ -1 → ∃ n, L w n = k
/-- A positive integer `k` is at least 1, so `R` hits `-k`. -/
theorem boundaryHitTime._proof_2 (k : ℤ) (hk : 0 < k) : 1 ≤ k := by sorry
/-- An integer `k` that is neither 0 nor positive is at most `-1`, so `L` hits `k`. -/
theorem boundaryHitTime._proof_4 (k : ℤ) (hk0 : ¬ k = 0) (hk : ¬ 0 < k) : k ≤ -1 := by sorry
/-- For `k ≥ 1` there is a time when `R = -k`. -/
theorem boundaryHitTime._proof_5 (w : ℕ → Fin 3) (h : BoundaryHitWitnesses w) (k : ℤ)
    (hk : 0 < k) : ∃ n, R w n = -k := h.rightHit k (boundaryHitTime._proof_2 k hk)
/-- For `k ≤ -1` there is a time when `L = k`. -/
theorem boundaryHitTime._proof_6 (w : ℕ → Fin 3) (h : BoundaryHitWitnesses w) (k : ℤ)
    (hk0 : ¬ k = 0) (hk : ¬ 0 < k) : ∃ n, L w n = k :=
  h.leftHit k (boundaryHitTime._proof_4 k hk0 hk)
/-- The time τ_k when x_k is first the initial vertex of the active edge: 0 for k = 0, the first
time R = -k for k ≥ 1, and the first time L = k for k ≤ -1. -/
def boundaryHitTime (w : ℕ → Fin 3)
    (h : BoundaryHitWitnesses w) (k : ℤ) : ℕ := by
  classical
  by_cases hk0 : k = 0
  · exact 0
  · by_cases hkpos : 0 < k
    · exact Nat.find (boundaryHitTime._proof_5 w h k hkpos)
    · exact Nat.find (boundaryHitTime._proof_6 w h k hk0 hkpos)
/-- The boundary vertex x_k of M_{0,∞}, numbered from west to east with λ_0 = (x_0,x_1). For k other
than 0 and 1 it is the initial vertex of the active edge at time τ_k. -/
def boundaryVertex (w : ℕ → Fin 3)
    (h : BoundaryHitWitnesses w) (k : ℤ) : ℕ := by
  classical
  by_cases hk0 : k = 0
  · exact 0
  · by_cases hk1 : k = 1
    · exact 1
    · exact activeInitial w (boundaryHitTime w h k)
end DirectedDistances.KMSW

/-! ## The three theorems -/

namespace DLQG1.Palomar
open MeasureTheory ProbabilityTheory Quiver
open DirectedDistances DirectedDistances.KMSW DirectedDistances.RandomWalk
open DirectedDistances.PlanarMap
open DirectedDistances.PaperProofs.Section7
open scoped ENNReal
/-- **Theorem 1.11.** For each `δ` in `(0,1)` there is `A > 1` such that, for every `r ≥ 1`, a
Boltzmann bipolar-oriented triangulation with right boundary length `r` and a marked left boundary
vertex has the following properties with probability at least `1 - δ`. The LDP from source to sink
is between `A⁻¹ r ^ (3/2)` and `A r ^ (3/2)`; the SDP from source to sink is at most `A r ^ (3/4)`;
and some right boundary vertex is at SDP at least `A⁻¹ r ^ (3/4)` from the source. -/
theorem thm_1_11 (δ : ℝ) (hδ : 0 < δ) (hδlt : δ < 1) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - δ ≤ (rightVertexMarkedBoltzmannLaw r).real
        {q : RightVertexMarkedBoltzmannSpace r |
          (A⁻¹ * (r : ℝ) ^ (3 / 2 : ℝ) ≤ (ldpLengthBase q.1.2.2.out.B : ℝ) ∧
            (ldpLengthBase q.1.2.2.out.B : ℝ) ≤ A * (r : ℝ) ^ (3 / 2 : ℝ)) ∧
          ENat.toENNReal (presentDartSDP q.1.2.2.out.B.map
            q.1.2.2.out.B.source q.1.2.2.out.B.sink) ≤
              ENNReal.ofReal (A * (r : ℝ) ^ (3 / 4 : ℝ)) ∧
          ∃ i : Fin (r + 1),
            ENNReal.ofReal (A⁻¹ * (r : ℝ) ^ (3 / 4 : ℝ)) ≤
              ENat.toENNReal (presentDartSDP q.1.2.2.out.B.map
                q.1.2.2.out.B.source (rightBoundaryVertex q i))} := by sorry
/-- **Theorem 1.12.** For each `δ` in `(0,1)` there is `A > 1` such that, for every `n ≥ 1`, with
probability at least `1 - δ` the cell `M_{0,n}` has a directed path of length at least
`A⁻¹ n ^ (3/4)`, and the LDP between any two of its vertices is at most `A n ^ (3/4)`. -/
theorem thm_1_12 (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ A : ℝ, 1 < A ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ iidCodeMeasure.real {ω : ℕ → Fin 3 |
        (∃ a b : StagePresentVertex (fun i => ω (i + 1)) n, ∃ q : Path a b,
          A⁻¹ * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (q.length : ℝ)) ∧
        (∀ x y : StagePresentVertex (fun i => ω (i + 1)) n,
          x.id < (kmswStage (fun i => ω (i + 1)) n).nextVertex →
          y.id < (kmswStage (fun i => ω (i + 1)) n).nextVertex →
          ldpSup x y ≤ ((⌊A * (n : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℕ) : WithBot ℕ))} := by sorry
/-- **Theorem 1.13.** For each `δ` in `(0,1)` there is `A > 1` such that, for every `n ≥ 1`, the
cell `M_{0,n}` has the following properties with probability at least `1 - δ`. Every lower boundary
vertex `x` has SDP at most `A n ^ (3/8)` to some upper boundary vertex `y`; every upper boundary
vertex `y` has SDP at most `A n ^ (3/8)` from some lower boundary vertex `x`; and some vertex `x_r`,
`r ≥ 1`, on the lower boundary to the right of the root edge has SDP at least `A⁻¹ n ^ (3/8)` from
`x_0`. (An infinite SDP counts as 0 in this last bound, so `x_r` is also reachable from `x_0`.) -/
theorem thm_1_13 (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ A : ℝ, 1 < A ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ iidCodeMeasure.real {ω : ℕ → Fin 3 |
        let w := fun i => ω (i + 1)
        (∀ x : ℕ,
          (∃ e ∈ (kmswStage w n).LL ++ (kmswStage w n).LR,
            (kmswStage w n).west e = x ∨ (kmswStage w n).east e = x) →
          ∃ y : ℕ,
            (∃ e ∈ (kmswStage w n).UL ++ (kmswStage w n).UR,
              (kmswStage w n).west e = y ∨ (kmswStage w n).east e = y) ∧
            sdp (⟨x⟩ : StagePresentVertex w n) ⟨y⟩ ≤
              (⌊A * (n : ℝ) ^ (3 / 8 : ℝ)⌋₊ : ℕ∞)) ∧
        (∀ y : ℕ,
          (∃ e ∈ (kmswStage w n).UL ++ (kmswStage w n).UR,
            (kmswStage w n).west e = y ∨ (kmswStage w n).east e = y) →
          ∃ x : ℕ,
            (∃ e ∈ (kmswStage w n).LL ++ (kmswStage w n).LR,
              (kmswStage w n).west e = x ∨ (kmswStage w n).east e = x) ∧
            sdp (⟨x⟩ : StagePresentVertex w n) ⟨y⟩ ≤
              (⌊A * (n : ℝ) ^ (3 / 8 : ℝ)⌋₊ : ℕ∞)) ∧
        (∃ h : BoundaryHitWitnesses w, ∃ r : ℕ, 1 ≤ r ∧
          (∃ e ∈ (kmswStage w n).LR,
            (kmswStage w n).west e = boundaryVertex w h (r : ℤ) ∨
              (kmswStage w n).east e = boundaryVertex w h (r : ℤ)) ∧
          A⁻¹ * (n : ℝ) ^ (3 / 8 : ℝ) ≤
            ((sdp (⟨boundaryVertex w h 0⟩ : StagePresentVertex w n)
              ⟨boundaryVertex w h (r : ℤ)⟩).toNat : ℝ))} := by sorry
end DLQG1.Palomar
