import Target

open Matrix


private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

private noncomputable def A : M4 :=
  !![0, 1/2, 1/4, 1/4;
     1/2, 0, 1/4, 1/4;
     1/4, 1/4, 0, 1/2;
     1/4, 1/4, 1/2, 0]

private noncomputable def B : M4 :=
  !![0, 5/12, 1/3, 1/4;
     3/4, 0, 1/4, 0;
     0, 1/4, 0, 3/4;
     1/4, 1/3, 5/12, 0]

private def W (a b c : ℝ) : M4 :=
  !![0,a,b,c; a,0,c,b; b,c,0,a; c,b,a,0]

private theorem trace_eq_of_conj {X Y : M4} (h : IsConj X Y) : trace X = trace Y := by
  obtain ⟨u, hu⟩ := h
  have he : (u : M4) * X * (↑u⁻¹ : M4) = Y := by
    rw [hu.eq, Matrix.mul_assoc, Units.mul_inv, mul_one]
  rw [← he, Matrix.trace_units_conj]

private theorem A_ds : A ∈ doublyStochastic ℝ (Fin 4) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · intro i
    fin_cases i <;> norm_num [A, Fin.sum_univ_four]
  · intro i
    fin_cases i <;> norm_num [A, Fin.sum_univ_four]

private theorem B_ds : B ∈ doublyStochastic ℝ (Fin 4) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [B]
  · intro i
    fin_cases i <;> norm_num [B, Fin.sum_univ_four]
  · intro i
    fin_cases i <;> norm_num [B, Fin.sum_univ_four]

private theorem B_conj : IsConj A B := by
  let S : M4 := !![1/2,1/2,-1/2,1/2; 3/2,1/2,1/2,-3/2; -3/2,1/2,1/2,3/2; 1/2,-1/2,1/2,1/2]
  let T : M4 := !![1/2,1/6,-1/6,1/2; 1/2,1/2,1/2,-1/2; -1/2,1/2,1/2,1/2; 1/2,-1/6,1/6,1/2]
  have hST : S*T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S,T,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
  have hTS : T*S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S,T,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
  refine ⟨⟨S,T,hST,hTS⟩, ?_⟩
  change S * A = B * S
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [S,A,B,Matrix.mul_apply,Fin.sum_univ_four]

private theorem matching_weights (a b c : ℝ) (habc : a+b+c=1)
    (ha0 : (a-1/2)*(a-1/4)^2=0)
    (hb0 : (b-1/2)*(b-1/4)^2=0)
    (hc0 : (c-1/2)*(c-1/4)^2=0) :
    ∃ σ : Equiv.Perm (Fin 4), W a b c = (σ.permMatrix ℝ).transpose * A * σ.permMatrix ℝ := by
  have split (x : ℝ) (h : (x-1/2)*(x-1/4)^2=0) : x=1/2 ∨ x=1/4 := by
    rcases mul_eq_zero.mp h with h|h
    · left; linarith
    · right
      by_contra hx
      exact (pow_ne_zero 2 (sub_ne_zero.mpr hx)) h
  rcases split a ha0 with ha|ha <;> rcases split b hb0 with hb|hb <;> rcases split c hc0 with hc'|hc' <;>
    try (exfalso; linarith)
  all_goals rw [ha,hb,hc']
  · use Equiv.refl _
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,W]
  · use Equiv.swap (1 : Fin 4) 2
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,W,Matrix.transpose_permMatrix,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv,Matrix.submatrix_apply,Equiv.swap_apply_def,Equiv.Perm.inv_def]
  · use Equiv.swap (1 : Fin 4) 3
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,W,Matrix.transpose_permMatrix,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv,Matrix.submatrix_apply,Equiv.swap_apply_def,Equiv.Perm.inv_def]

private theorem symmetric_rigid (X : M4) (hX : X ∈ doublyStochastic ℝ (Fin 4))
    (hs : X.IsSymm) (hc : IsConj A X) :
    ∃ σ : Equiv.Perm (Fin 4), X = (σ.permMatrix ℝ).transpose * A * σ.permMatrix ℝ := by
  have ht := trace_eq_of_conj hc
  norm_num [A, Matrix.trace, Fin.sum_univ_four] at ht
  have hn (i j : Fin 4) : 0 ≤ X i j := nonneg_of_mem_doublyStochastic hX
  have hd (i : Fin 4) : X i i = 0 := by
    have h0 : X 0 0 = 0 := by linarith [hn 0 0, hn 1 1, hn 2 2, hn 3 3]
    have h1 : X 1 1 = 0 := by linarith [hn 0 0, hn 1 1, hn 2 2, hn 3 3]
    have h2 : X 2 2 = 0 := by linarith [hn 0 0, hn 1 1, hn 2 2, hn 3 3]
    have h3 : X 3 3 = 0 := by linarith [hn 0 0, hn 1 1, hn 2 2, hn 3 3]
    fin_cases i <;> assumption
  have he (i j : Fin 4) : X i j = X j i := by
    exact congr_fun (congr_fun hs.eq j) i
  have hr (i : Fin 4) := sum_row_of_mem_doublyStochastic hX i
  simp only [Fin.sum_univ_four] at hr
  let a := X 0 1
  let b := X 0 2
  let c := X 0 3
  have habc : a+b+c=1 := by
    dsimp [a,b,c]
    linarith [hr 0, hd 0]
  have h12 : X 1 2 = c := by
    dsimp [c]
    linarith [hr 0,hr 1,hr 2,hr 3,hd 0,hd 1,hd 2,hd 3,he 0 1,he 0 2,he 0 3,he 1 2,he 1 3,he 2 3]
  have h13 : X 1 3 = b := by
    dsimp [b]
    linarith [hr 0,hr 1,hr 2,hr 3,hd 0,hd 1,hd 2,hd 3,he 0 1,he 0 2,he 0 3,he 1 2,he 1 3,he 2 3]
  have h23 : X 2 3 = a := by
    dsimp [a]
    linarith [hr 0,hr 1,hr 2,hr 3,hd 0,hd 1,hd 2,hd 3,he 0 1,he 0 2,he 0 3,he 1 2,he 1 3,he 2 3]
  have hW : X = W a b c := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W,a,b,c,hd,h12,h13,h23,he] <;> exact he _ _
  have h2 := trace_eq_of_conj (hc.pow 2)
  have h3 := trace_eq_of_conj (hc.pow 3)
  rw [hW] at h2 h3
  simp only [pow_succ, pow_zero, one_mul, Matrix.trace, Fin.sum_univ_four] at h2 h3
  norm_num [A,W,Matrix.mul_apply,Fin.sum_univ_four] at h2 h3
  have hsq : a^2+b^2+c^2 = 3/8 := by nlinarith [h2]
  have hp : a*b*c = 1/32 := by nlinarith [h3]
  have hpair : a*b+a*c+b*c = 5/16 := by nlinarith [congrArg (fun x : ℝ => x^2) habc]
  have ha0 : (a-1/2)*(a-1/4)^2=0 := by
    linear_combination a^2*habc - a*hpair + hp
  have hb0 : (b-1/2)*(b-1/4)^2=0 := by
    linear_combination b^2*habc - b*hpair + hp
  have hc0 : (c-1/2)*(c-1/4)^2=0 := by
    linear_combination c^2*habc - c*hpair + hp
  rw [hW]
  exact matching_weights a b c habc ha0 hb0 hc0

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have ha : A.IsSymm := by
    change A.transpose = A
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,Matrix.transpose_apply]
  obtain ⟨σ,hσ⟩ := h 4 (by decide) A A_ds ha symmetric_rigid B B_ds B_conj
  have hb : B.IsSymm := by
    change B.transpose = B
    rw [hσ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ha.eq, Matrix.mul_assoc]
  have hc := congr_fun (congr_fun hb.eq (0 : Fin 4)) (1 : Fin 4)
  norm_num [B,Matrix.transpose_apply] at hc
