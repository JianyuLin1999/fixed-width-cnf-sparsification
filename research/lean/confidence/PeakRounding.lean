import PeakBoxes

/-!
# Making the uniform price strict at every interior level
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

theorem fine_grid (ht : 0 < t) (hδ : 0 < δ) (hT : 0 ≤ T) (hu : T ≤ 1) :
    ∃ (m n : ℕ) (q : ℝ), 0 < q ∧ t*q < 1 ∧ T < m*q ∧ 1 ≤ n*q ∧
      Real.exp (-(t*T+δ)) ≤ (1-t*q)^m ∧ Real.exp (-(t+δ)) ≤ (1-t*q)^n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t*(1+t+δ)/δ)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let q := (n:ℝ)⁻¹
  let m := ⌊T*n⌋₊+1
  have hq : 0 < q := inv_pos.mpr hn'
  have he : (n:ℝ)*q = 1 := mul_inv_cancel₀ hn'.ne'
  have ha : (t*q)*(1+t+δ) < δ := by
    have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hn) hq
    linarith [congrArg (fun x : ℝ => x*δ) he]
  have hp : t*q < 1 := by
    by_contra! hh
    linarith [le_mul_of_one_le_left (show 0 ≤ 1+t+δ by positivity) hh]
  have hl : T < (m:ℝ)*q := by
    have hh := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (T*n)) hq
    rw [mul_assoc,he,mul_one] at hh
    simpa only [m,Nat.cast_add,Nat.cast_one]
  have hh : (m:ℝ)*q ≤ T+q := by
    have h := Nat.floor_le (show 0 ≤ T*n by positivity)
    have hx := mul_le_mul_of_nonneg_right h hq.le
    rw [mul_assoc,he,mul_one] at hx
    unfold m
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_left hx _
  refine ⟨m,n,q,hq,hp,hl,he.ge,(price_tail hp ?_).le,(price_tail hp ?_).le⟩
  · linarith [mul_le_mul_of_nonneg_left hh ht.le,
      mul_le_mul_of_nonneg_right hu (show 0 ≤ t^2*q by positivity)]
  linarith [congrArg (fun x : ℝ => t*x) he, mul_pos ht hq]

theorem approach (ht : 0 < t) (hδ : 0 < δ) (hT : 0 ≤ T) (hu : T ≤ 1) (i : ℕ) :
    ∃ (W : Finset ℕ) (H : Graph ℕ) (q : ℝ), 0 < q ∧ t*q < 1 ∧ ranked H W (i+1) ∧
      (∀ G, Covers G H → T ≤ ∑ F ∈ G, q^F.card) ∧
      (T < 1 → ∀ G, Covers G H → T < ∑ F ∈ G, q^F.card) ∧
      1-coin W (t*q) (okay H) ≤
        (1-Real.exp (-(t*T+δ)))*(1-Real.exp (-(t+δ)))^i := by
  obtain ⟨m,n,q,hq,hp,hm,hn,ha,hb⟩ := fine_grid ht hδ hT hu
  obtain ⟨W,H,hr,hc,he⟩ := exact_boxes hq (le_min (hT.trans hm.le) zero_le_one)
    (min_le_right _ _) (min_le_left _ _) hn i
  refine ⟨W,H,q,hq,hp,hr,fun G hg => (le_min hm.le hu).trans (hc G hg),
    fun hu G hg => lt_of_lt_of_le (lt_min hm hu) (hc G hg),?_⟩
  rw [he _ hp]
  have hh (k : ℕ) : 0 ≤ 1-(1-t*q)^k := sub_nonneg.mpr
    (pow_le_one₀ (sub_pos.mpr hp).le (sub_le_self _ (mul_pos ht hq).le))
  exact mul_le_mul (sub_le_sub_left ha 1)
    (pow_le_pow_left₀ (hh n) (sub_le_sub_left hb 1) i) (pow_nonneg (hh n) _)
    ((hh m).trans (sub_le_sub_left ha _))

end
end Flagship.Containers.Routing.Precision
