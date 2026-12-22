/-
Copyright (c) 2026 DirectedDistances contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DirectedDistances.Paper.Section1.BoltzmannLDP
public import DirectedDistances.Paper.Section1.CellLDP
public import DirectedDistances.Paper.Section1.CellSDP

/-!
# Proofs of Theorems 1.11, 1.12 and 1.13

The statements are those of `ChallengeFinite.lean`. The definitions come from the library, and each
theorem is the corresponding library theorem.
-/

public section
namespace DLQG1.Palomar
open MeasureTheory ProbabilityTheory Quiver
open DirectedDistances DirectedDistances.KMSW DirectedDistances.RandomWalk
open DirectedDistances.PlanarMap
open DirectedDistances.PaperProofs.Section7
open scoped ENNReal

/-- Theorem 1.11, from `DirectedDistances.Paper.Section1.thm_boltzmann_ldp`. -/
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
                q.1.2.2.out.B.source (rightBoundaryVertex q i))} := by
  exact DirectedDistances.Paper.Section1.thm_boltzmann_ldp δ hδ hδlt

/-- Theorem 1.12, from `DirectedDistances.Paper.Section1.thm_cell_ldp`. -/
theorem thm_1_12 (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ A : ℝ, 1 < A ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ iidCodeMeasure.real {ω : ℕ → Fin 3 |
        (∃ a b : StagePresentVertex (fun i => ω (i + 1)) n, ∃ q : Path a b,
          A⁻¹ * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (q.length : ℝ)) ∧
        (∀ x y : StagePresentVertex (fun i => ω (i + 1)) n,
          x.id < (kmswStage (fun i => ω (i + 1)) n).nextVertex →
          y.id < (kmswStage (fun i => ω (i + 1)) n).nextVertex →
          ldpSup x y ≤ ((⌊A * (n : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℕ) : WithBot ℕ))} := by
  exact DirectedDistances.Paper.Section1.thm_cell_ldp δ hδ hδ1

/-- Theorem 1.13, from `DirectedDistances.Paper.Section1.thm_cell_sdp`. -/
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
              ⟨boundaryVertex w h (r : ℤ)⟩).toNat : ℝ))} := by
  exact DirectedDistances.Paper.Section1.thm_cell_sdp δ hδ hδ1

end DLQG1.Palomar
