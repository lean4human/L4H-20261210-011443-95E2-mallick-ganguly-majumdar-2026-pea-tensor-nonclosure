-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Quantum.Entanglement.SchmidtNumber.PartiallyEntanglementAnnihilatingTensorRefutation

open D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteEAM (SchmidtNumberLE)
open D5.S3.Quantum.Entanglement.SchmidtNumber.PartiallyEntanglementAnnihilatingTensorRefutation
  (IsPEA alignedTensor result)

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
  constructor
  · rintro ⟨hcptp, hnonlocal, hlt, houtput⟩
    exact ⟨hcptp, hnonlocal, hlt, fun ρ hpos htr =>
      (mgmPeaSchmidtNumberLE_iff (E ρ)).mp (houtput ρ hpos htr)⟩
  · rintro ⟨hcptp, hnonlocal, hlt, houtput⟩
    exact ⟨hcptp, hnonlocal, hlt, fun ρ hpos htr =>
      (mgmPeaSchmidtNumberLE_iff (E ρ)).mpr (houtput ρ hpos htr)⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  intro d r E F hE hF
  have haligned : mgmPeaAlignedTensor E F = alignedTensor E F := rfl
  rw [← haligned]
  exact (mgmPeaIsPEA_iff (mgmPeaAlignedTensor E F)).mp
    (h d r E F ((mgmPeaIsPEA_iff E).mpr hE) ((mgmPeaIsPEA_iff F).mpr hF))
