import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    let ds : Set (Matrix (Fin n) (Fin n) ℝ) := doublyStochastic ℝ (Fin n)
    let permSimilar (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
      ∃ σ : Equiv.Perm (Fin n),
        B = (σ.permMatrix ℝ).transpose * A * σ.permMatrix ℝ
    ∀ A : Matrix (Fin n) (Fin n) ℝ,
      A ∈ ds → A.IsSymm →
      (∀ B : Matrix (Fin n) (Fin n) ℝ,
        B ∈ ds → B.IsSymm → IsConj A B → permSimilar A B) →
      ∀ B : Matrix (Fin n) (Fin n) ℝ,
        B ∈ ds → IsConj A B → permSimilar A B
