import WordCut

/-!
# Uniform estimates on all legal sets after replacement
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable {l : ℕ} [AddGroup J] [Nontrivial J] [Nonempty ι]

def patterns (ι J : Type) [Fintype ι] [Fintype J] (δ : ℝ) :=
  univ.filter (fun A : Finset (ι → J) => dense A δ)

theorem copies_in (h : Fit ι J l t) (hc : 0 < c) (hs : c ≤ 1)
    (hm : 1 ≤ δ * Fintype.card ι) (hd : 4*δ ≤ c^Fintype.card J) :
    blow (patterns ι J δ) l ⊆ cut ι J l t c := by
  intro E he
  obtain ⟨B,hB,a,rfl⟩ := in_blow.mp he
  have hh : dense B δ := (mem_filter.mp hB).2
  exact saturated_cut h hc hs hm hd (by rw [count_copy]; exact hh.2.1)
    (by rw [downstairs_copy]; exact hh)

omit [Nontrivial J] in
theorem max_patterns (hp : 0 < δ) (he : (Fintype.card J:ℝ)^2 ≤ a*δ^2*Fintype.card ι)
    {A : Finset (ι → J)} (ha : Legal (patterns ι J δ) A) :
    (A.card:ℝ) ≤ a * Fintype.card (ι → J) := by
  have hi : 0 < Fintype.card ι := Fintype.card_pos
  have hh := rainbow (A:=A) hi hp fun B hb hd =>
    ha B (mem_filter.mpr ⟨mem_univ _,hd⟩) hb
  have hj := hh.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ (show 0 < δ^2 * (Fintype.card ι:ℝ) by positivity)
  linarith

omit [Nontrivial J] in
theorem max_copies (hl : 0 < l) (hp : 0 < δ)
    (he : (Fintype.card J:ℝ)^2 ≤ a*δ^2*Fintype.card ι)
    {X : Finset (Sheet ι J l)} (hx : Legal (blow (patterns ι J δ) l) X) :
    (X.card:ℝ) ≤ a * Fintype.card (Sheet ι J l) := by
  have h₁ := max_patterns hp he ((blow_legal X hl).mp hx)
  have h₂ : (X.card:ℝ) ≤ (downstairs X).card*(l:ℝ) := by exact_mod_cast project_size X
  unfold Sheet
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) l)]

omit [Nontrivial J] in
theorem pattern_cost (hl : 0 < l) (hq : 1 ≤ q*l) (hp : 0 < δ)
    (he : (Fintype.card J:ℝ)^2 ≤ a*δ^2*Fintype.card ι) (ha : a ≤ ε) :
    Heavy q ((1-ε)*q*Fintype.card (Sheet ι J l)) (blow (patterns ι J δ) l) := by
  have hh (A : Finset (ι → J)) (h : Legal (patterns ι J δ) A) :
      (1-ε)*Fintype.card (ι → J) ≤ ((univ \ A).card:ℝ) := by
    have h₁ := max_patterns hp he h
    rw [card_univ_sdiff,Nat.cast_sub (card_le_univ _)]
    linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) (Fintype.card (ι → J)))]
  convert large_section hl hq hh using 1
  unfold Sheet
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

theorem debt_lower (h : Fit ι J l t) :
    t * (Fintype.card (Sheet ι J l) / (Fintype.card J:ℝ)) -
      Real.log (2*Fintype.card (ι × J)) ≤ D (spread ι J l) univ t ∅ := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ι × J))
  have hl : Legal (spread ι J l) ∅ := legal_hole (e:=e) (by simp [downstairs,holes])
  have hh := Real.log_le_log (Z_pos h.ht hl univ) (upper_zero h)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,size] at hh
  unfold Sheet D
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_div_right_comm]
  linarith

end
end Flagship.Containers.Routing.Sprinkle.Words
