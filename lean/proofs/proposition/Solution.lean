-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Quantum.Entanglement.SchmidtNumber.PartiallyEntanglementAnnihilatingTensorRefutation

open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open D5.S3.Quantum.QuantumChannels.ChannelAssemblageLOSRRefutation (IsCPTP)
open D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteEAM (SchmidtNumberLE)
open D5.S3.Quantum.Entanglement.SchmidtNumber.PartiallyEntanglementAnnihilatingTensorRefutation
  (NonLocal IsPEA alignedTensor claim result)

set_option maxRecDepth 4096 in
private theorem mgmPeaTensor_eq_kron {A C : Type}
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (E : MGMPeaMap A) (F : MGMPeaMap C) :
    mgmPeaTensor E F = MatrixMap.kron E F := by
  rfl

set_option maxRecDepth 4096 in
private theorem mgmPeaCPTP_iff {A : Type} [Fintype A] [DecidableEq A] (E : MGMPeaMap A) :
    mgmPeaCPTP E ↔ IsCPTP E := by
  rfl

private theorem mgmPeaSchmidtNumberLE_iff {d r : ℕ} (ρ : MGMPeaOp d) :
    mgmPeaSchmidtNumberLE ρ r ↔ SchmidtNumberLE ρ r := by
  constructor
  · rintro ⟨n, p, v, hunit, hp, hsum, hrank, hρ⟩
    refine ⟨n, p, fun k => ⟨v k, hunit k⟩, hp, hsum, ?_, ?_⟩
    · exact hrank
    · exact hρ
  · rintro ⟨n, p, u, hp, hsum, hrank, hρ⟩
    refine ⟨n, p, fun k => (u k).vec, fun k => (u k).normalized', hp, hsum, ?_, ?_⟩
    · exact hrank
    · exact hρ

private theorem mgmPeaIsPEA_iff {d r : ℕ} (E : MGMPeaMap (Fin d × Fin d)) :
    mgmPeaIsPEA d r E ↔ IsPEA d r E := by
  unfold mgmPeaIsPEA IsPEA NonLocal
  simp only [mgmPeaCPTP_iff, mgmPeaTensor_eq_kron, mgmPeaSchmidtNumberLE_iff]

private theorem mgmPeaAlignedTensor_eq {d : ℕ} (E F : MGMPeaMap (Fin d × Fin d)) :
    mgmPeaAlignedTensor E F = alignedTensor E F := by
  unfold mgmPeaAlignedTensor alignedTensor
  rw [mgmPeaTensor_eq_kron]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  apply result
  unfold claim
  intro d r E F hE hF
  rw [← mgmPeaAlignedTensor_eq E F]
  exact (mgmPeaIsPEA_iff (mgmPeaAlignedTensor E F)).mp
    (h d r E F ((mgmPeaIsPEA_iff E).mpr hE) ((mgmPeaIsPEA_iff F).mpr hF))
