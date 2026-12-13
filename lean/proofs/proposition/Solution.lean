import Target

theorem Hanson.obstruction (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) (hu : a ≤ 16 / 25) (hv : a + b ≤ 160 / 169)
    (hd : Real.sqrt (1 / 2 * ((12 / 13 - Real.sqrt a)^2 +
      (5 / 13 - Real.sqrt b)^2 + (0 - Real.sqrt c)^2)) ≤ Real.sqrt (2 / 65)) : False := by
  have hh := (Real.sqrt_le_sqrt_iff (by norm_num : (0 : ℝ) ≤ 2 / 65)).mp hd
  -- Tangents to the square root at the first two coordinates of the boundary point.
  nlinarith only [hh, hs, hu, hv, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc,
    sq_nonneg (Real.sqrt a - 4 / 5), sq_nonneg (Real.sqrt b - 3 / 5)]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  specialize claim 3 (by decide)
  let p : Fin 3 → ℝ := ![(12 / 13 : ℝ)^2, (5 / 13 : ℝ)^2, 0]
  let u : Fin 3 → ℝ := ![(4 / 5 : ℝ)^2, (3 / 5 : ℝ)^2, 0]
  let v : Fin 3 → ℝ := ![(12 / 13 : ℝ)^2, (4 / 13 : ℝ)^2, (3 / 13 : ℝ)^2]
  have hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := by
    constructor
    · intro i
      fin_cases i <;> norm_num [p]
    · norm_num [p, Fin.sum_univ_succ]
  obtain ⟨r, ⟨⟨hr, hs⟩, hd⟩, hm⟩ := claim p hp (Real.sqrt (2 / 65)) (by positivity)
  have mu := hm u (by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [u]
    · norm_num [u, Fin.sum_univ_succ]
    · apply Real.sqrt_le_sqrt
      norm_num [p, u, Fin.sum_univ_succ, Real.sqrt_sq_eq_abs])
  have mv := hm v (by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [v]
    · norm_num [v, Fin.sum_univ_succ]
    · apply Real.sqrt_le_sqrt
      norm_num [p, v, Fin.sum_univ_succ, Real.sqrt_sq_eq_abs])
  obtain ⟨A, hA, ha⟩ := mu.1 {0} (by decide)
  obtain ⟨B, hB, hb⟩ := mv.1 {0, 1} (by decide)
  have hu : r 0 ≤ 16 / 25 := by
    have h : A = {0} ∨ A = {1} ∨ A = {2} := by
      revert hA
      exact (by decide : ∀ S : Finset (Fin 3), S.card = ({0} : Finset (Fin 3)).card →
        S = {0} ∨ S = {1} ∨ S = {2}) A
    rcases h with h | h | h <;> rw [h] at ha <;> norm_num [u] at ha <;> linarith
  have hv : r 0 + r 1 ≤ 160 / 169 := by
    have h : B = {0, 1} ∨ B = {0, 2} ∨ B = {1, 2} := by
      revert hB
      exact (by decide : ∀ S : Finset (Fin 3), S.card = ({0, 1} : Finset (Fin 3)).card →
        S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2}) B
    rcases h with h | h | h <;> rw [h] at hb <;> norm_num [v] at hb <;> linarith
  apply Hanson.obstruction (r 0) (r 1) (r 2) (hr 0) (hr 1) (hr 2) _ hu hv
  · simpa [p, Fin.sum_univ_succ, Real.sqrt_sq_eq_abs, add_assoc,
      abs_of_pos (by norm_num : (0 : ℝ) < 12 / 13),
      abs_of_pos (by norm_num : (0 : ℝ) < 5 / 13)] using hd
  · simpa [Fin.sum_univ_succ, add_assoc] using hs
