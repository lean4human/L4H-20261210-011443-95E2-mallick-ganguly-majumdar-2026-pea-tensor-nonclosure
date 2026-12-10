import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

abbrev MGMPeaMap (A : Type) := Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ

/-- Tensor product of matrix maps, expressed using the two matrix-unit bases. -/
noncomputable def mgmPeaTensor {A C : Type}
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (E : MGMPeaMap A) (F : MGMPeaMap C) : MGMPeaMap (A × C) :=
  let basis := Module.Basis.tensorProduct (Matrix.stdBasis ℂ A A) (Matrix.stdBasis ℂ C C)
  let tensorMatrix := LinearMap.toMatrix basis basis (TensorProduct.map E F)
  let regroup := Equiv.prodProdProdComm A A C C
  let productBasis := Matrix.stdBasis ℂ (A × C) (A × C)
  Matrix.toLin productBasis productBasis (Matrix.reindex regroup regroup tensorMatrix)

/-- Complete positivity under every finite identity amplification, and trace preservation. -/
def mgmPeaCPTP {A : Type} [Fintype A] [DecidableEq A] (E : MGMPeaMap A) : Prop :=
  (∀ (k : ℕ) ⦃X : Matrix (A × Fin k) (A × Fin k) ℂ⦄,
    X.PosSemidef → (mgmPeaTensor E (LinearMap.id : MGMPeaMap (Fin k)) X).PosSemidef) ∧
  ∀ X, (E X).trace = X.trace

abbrev MGMPeaOp (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- A finite convex decomposition into unit pure states of Schmidt rank at most r. -/
def mgmPeaSchmidtNumberLE {d : ℕ} (ρ : MGMPeaOp d) (r : ℕ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (v : Fin n → Fin d × Fin d → ℂ),
    (∀ k, ∑ x : Fin d × Fin d, ‖v k x‖ ^ 2 = 1) ∧
    (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
    (∀ k, (Matrix.of (fun i j : Fin d => v k (i, j))).rank ≤ r) ∧
    ρ = ∑ k, (p k : ℂ) • Matrix.of (fun i j => v k i * star (v k j))

/-- The non-local class in IV.A of Mallick, Ganguly and Majumdar. -/
def mgmPeaIsPEA (d r : ℕ) (E : MGMPeaMap (Fin d × Fin d)) : Prop :=
  mgmPeaCPTP E ∧
    (¬ ∃ E₁ E₂ : MGMPeaMap (Fin d), mgmPeaCPTP E₁ ∧ mgmPeaCPTP E₂ ∧
      E = mgmPeaTensor E₁ E₂) ∧
    r < d ∧ ∀ ρ : MGMPeaOp d, ρ.PosSemidef → ρ.trace = 1 → mgmPeaSchmidtNumberLE (E ρ) r

/-- Group the two first parties together, and the two second parties together. -/
noncomputable def mgmPeaAlignedTensor {d : ℕ}
    (E F : MGMPeaMap (Fin d × Fin d)) : MGMPeaMap (Fin (d * d) × Fin (d * d)) :=
  let regroup := (Equiv.prodProdProdComm (Fin d) (Fin d) (Fin d) (Fin d)).trans
    (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)
  let reindex := Matrix.reindexLinearEquiv ℂ ℂ regroup regroup
  reindex.toLinearMap.comp ((mgmPeaTensor E F).comp reindex.symm.toLinearMap)

/-- Closure under the aligned tensor product at the same Schmidt-number threshold. -/
def wishpool_target_prop : Prop :=
  ∀ (d r : ℕ) (E F : MGMPeaMap (Fin d × Fin d)),
    mgmPeaIsPEA d r E → mgmPeaIsPEA d r F →
      mgmPeaIsPEA (d * d) r (mgmPeaAlignedTensor E F)
