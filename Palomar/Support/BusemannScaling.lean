/-
Copyright (c) 2026 DirectedDistances contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Palomar.Support.BusemannIdentified
public import Palomar.Support.BusemannPaths

/-! The laws of the rescaled Busemann functions of `Challenge.lean` agree with the library. -/

@[expose] public section
namespace DLQG1.Palomar.Model.RandomWalk
theorem wholePlaneIIDCodeMeasure_isProbabilityMeasure :
    MeasureTheory.IsProbabilityMeasure wholePlaneIIDCodeMeasure := by
  change MeasureTheory.IsProbabilityMeasure DirectedDistances.RandomWalk.wholePlaneIIDCodeMeasure
  infer_instance
attribute [instance] wholePlaneIIDCodeMeasure_isProbabilityMeasure
end DLQG1.Palomar.Model.RandomWalk
namespace DLQG1.Palomar.Model.PaperProofs.Section1
open MeasureTheory Filter
open DLQG1.Palomar.Model.Probability
open DLQG1.Palomar.Model.PaperProofs.Section7
open scoped Topology
noncomputable def identifiedLDPScalingPath (n : ℕ) (W : ℤ → Fin 3) : WholeLineCadlag :=
  ldpScalingPath (identifiedLDPBusemann W) n
noncomputable def identifiedSDPScalingPath (n : ℕ) (W : ℤ → Fin 3) : WholeLineCadlag :=
  sdpScalingPath (identifiedSDPBusemann W) n
theorem identifiedLDPScalingPath_eq_source (n : ℕ) :
    identifiedLDPScalingPath n = sourceLDPScalingPath n := by
  funext W
  simp only [identifiedLDPScalingPath, sourceLDPScalingPath, identifiedLDPBusemann_eq_source]
theorem identifiedSDPScalingPath_eq_source (n : ℕ) :
    identifiedSDPScalingPath n = sourceSDPScalingPath n := by
  funext W
  simp only [identifiedSDPScalingPath, sourceSDPScalingPath, identifiedSDPBusemann_eq_source]
theorem aemeasurable_identifiedLDPScalingPath (n : ℕ) :
    AEMeasurable (identifiedLDPScalingPath n)
      DLQG1.Palomar.Model.RandomWalk.wholePlaneIIDCodeMeasure := by
  rw [identifiedLDPScalingPath_eq_source]
  exact aemeasurable_sourceLDPScalingPath n
theorem aemeasurable_identifiedSDPScalingPath (n : ℕ) :
    AEMeasurable (identifiedSDPScalingPath n)
      DLQG1.Palomar.Model.RandomWalk.wholePlaneIIDCodeMeasure := by
  rw [identifiedSDPScalingPath_eq_source]
  exact aemeasurable_sourceSDPScalingPath n
noncomputable def identifiedLDPScalingLaw (n : ℕ) : ProbabilityMeasure WholeLineCadlag :=
  ⟨DLQG1.Palomar.Model.RandomWalk.wholePlaneIIDCodeMeasure.map (identifiedLDPScalingPath n),
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_identifiedLDPScalingPath n)).2 inferInstance⟩
noncomputable def identifiedSDPScalingLaw (n : ℕ) : ProbabilityMeasure WholeLineCadlag :=
  ⟨DLQG1.Palomar.Model.RandomWalk.wholePlaneIIDCodeMeasure.map (identifiedSDPScalingPath n),
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_identifiedSDPScalingPath n)).2 inferInstance⟩
theorem identifiedLDPScalingLaw_eq_source (n : ℕ) :
    identifiedLDPScalingLaw n = sourceLDPScalingLaw n := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ _ = Measure.map _ _
  rw [identifiedLDPScalingPath_eq_source]
  rfl
theorem identifiedSDPScalingLaw_eq_source (n : ℕ) :
    identifiedSDPScalingLaw n = sourceSDPScalingLaw n := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ _ = Measure.map _ _
  rw [identifiedSDPScalingPath_eq_source]
  rfl
end DLQG1.Palomar.Model.PaperProofs.Section1
