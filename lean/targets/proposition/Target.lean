import Mathlib

def wishpool_target_prop : Prop := (
∀ d : ℕ, 0 < d →
  let isProbability : (Fin d → ℝ) → Prop := fun v =>
    (∀ i, 0 ≤ v i) ∧ Finset.sum Finset.univ v = 1
  let inBall : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → Prop := fun p ε q =>
    isProbability q ∧
      Real.sqrt ((1 / 2 : ℝ) * Finset.sum Finset.univ
        (fun i : Fin d => (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2)) ≤ ε
  let majorizedBy : (Fin d → ℝ) → (Fin d → ℝ) → Prop := fun r q =>
    (∀ A : Finset (Fin d), A.card < d →
      ∃ B : Finset (Fin d), B.card = A.card ∧ Finset.sum A r ≤ Finset.sum B q) ∧
    Finset.sum Finset.univ r = Finset.sum Finset.univ q
  ∀ p : Fin d → ℝ, isProbability p →
    ∀ ε : ℝ, 0 < ε →
      ∃ r : Fin d → ℝ, inBall p ε r ∧ ∀ q : Fin d → ℝ, inBall p ε q → majorizedBy r q
)
