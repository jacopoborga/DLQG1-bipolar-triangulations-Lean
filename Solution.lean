/-
Copyright (c) 2026 DirectedDistances contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Palomar.Support.BusemannScaling
public import DirectedDistances.Paper.Section1.BusemannProperty
public import DirectedDistances.Paper.Section1.BusemannTail

/-!
# Proofs of Theorems 1.4, 1.6, 1.7 and 1.8

The statements are those of `Challenge.lean`. The modules in `Palomar/Support` show that the
definitions used there agree with the library, and each theorem then follows from the library.
-/

public section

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
    (∃! X : ℤ → ℤ, IsIdentifiedM0BusemannLDP D X) := DLQG1.Palomar.Transport.busemann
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
        (𝓝 ((probabilityProduct μS νS).map wholeLineGlueZero)) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [DirectedDistances.Paper.Section1.thm_busemann_conv.1] with W hW
    apply (identifiedLDPWitness_iff_source W _).mpr
    simpa only [identifiedLDPBusemann_eq_source] using hW
  · filter_upwards [DirectedDistances.Paper.Section1.thm_busemann_conv.2.1] with W hW
    apply (identifiedSDPWitness_iff_source W _).mpr
    simpa only [identifiedSDPBusemann_eq_source] using hW
  · have hL : identifiedLDPScalingLaw = sourceLDPScalingLaw :=
      funext identifiedLDPScalingLaw_eq_source
    have hS : identifiedSDPScalingLaw = sourceSDPScalingLaw :=
      funext identifiedSDPScalingLaw_eq_source
    simpa only [hL, hS] using full_functional_scaling_source_transport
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
        wholePlaneIIDCodeMeasure wholePlaneIIDCodeMeasure)) := by
  simpa only [wholePlaneIIDCodeMeasure_eq_source, identifiedLDPWitness_iff_source,
    identifiedSDPWitness_iff_source, identifiedLDPBusemann_eq_source,
    identifiedSDPBusemann_eq_source] using DirectedDistances.Paper.Section1.thm_busemann_property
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
          ∂wholePlaneIIDCodeMeasure) = 0) := by
  simpa only [wholePlaneIIDCodeMeasure_eq_source, identifiedLDPWitness_iff_source,
    identifiedSDPWitness_iff_source, identifiedLDPBusemann_eq_source,
    identifiedSDPBusemann_eq_source] using DirectedDistances.Paper.Section1.thm_busemann_tail
end DLQG1.Palomar
