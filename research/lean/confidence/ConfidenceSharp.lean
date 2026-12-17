import ConfidenceExample

/-!
# Any smaller coefficient on the natural logarithm fails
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

theorem points_at (hr : 1 ≤ r) (ht : 0 ≤ t) (ht' : 1/2 < T)
    (he : t*T < L) :
    ∃ (n : ℕ) (p q : ℝ) (H : Graph (Fin n)),
      0 < q ∧ q ≤ 1 ∧ 0 ≤ p ∧ p < 1 ∧ p = q*t ∧ ranked H univ r ∧
      (∀ G, Covers G H → 1/2 < ∑ F ∈ G, q^F.card) ∧
      Real.exp (-L) < coin univ p (okay H) := by
  have hu : 0 < T := by linarith
  have hl : 0 < L := (mul_nonneg ht hu.le).trans_lt he
  have hd : 0 < L-t*T := sub_pos.mpr he
  obtain ⟨n,hn⟩ := exists_nat_gt (max T (L*(t*T)/(L-t*T)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have hn₀ : 0 < (n:ℝ) := hu.trans h₁
  let q := T/n
  let p := q*t
  have hq : 0 < q := div_pos hu hn₀
  have hp : 0 ≤ p := mul_nonneg hq.le ht
  have H : n*p = t*T := by unfold p q;field_simp
  have hv : t*T < L*(1-p) := by
    have hz := (div_lt_iff₀ hd).mp h₂
    rw [←H] at hz ⊢
    apply lt_of_mul_lt_mul_left _ hn₀.le
    linarith
  have ha : p < 1 := by
    by_contra! h
    exact (mul_nonneg ht hu.le).not_gt (hv.trans_le (mul_nonpos_of_nonneg_of_nonpos hl.le
      (sub_nonpos.mpr h)))
  refine ⟨n,p,q,singles univ,hq,(div_le_one hn₀).mpr h₁.le,hp,ha,rfl,?_,?_,?_⟩
  · intro E hE
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hE
    exact ⟨singleton_nonempty _,subset_univ _,by simpa using hr⟩
  · intro G hg
    rw [point_price _ hg,card_univ,Fintype.card_fin]
    unfold q
    rwa [mul_div_cancel₀ T hn₀.ne']
  rw [point_probability,card_univ,Fintype.card_fin]
  exact price_tail ha (H.le.trans_lt hv)

theorem sharp (hr : 1 ≤ r) (hc : 0 ≤ c) (hc' : c < 2) (ha : 0 ≤ a) (L₀ : ℝ) :
    ∃ (L : ℝ) (n : ℕ) (p q : ℝ) (H : Graph (Fin n)),
      L₀ < L ∧ 0 < L ∧ 0 < q ∧ q ≤ 1 ∧ 0 ≤ p ∧ p < 1 ∧ p = q*(a+c*L) ∧ ranked H univ r ∧
      (∀ G, Covers G H → 1/2 < ∑ F ∈ G, q^F.card) ∧
      Real.exp (-L) < coin univ p (okay H) := by
  let T := (4-c)/4
  have ht : 1/2 < T := by unfold T;linarith
  have hd : 0 < 1-c*T := by
    unfold T
    nlinarith [sq_pos_of_pos (sub_pos.mpr hc')]
  obtain ⟨L,hL⟩ := exists_gt (max (max L₀ 0) (a*T/(1-c*T)))
  rw [max_lt_iff,max_lt_iff] at hL
  have he : (a+c*L)*T < L := by linarith [(div_lt_iff₀ hd).mp hL.2]
  obtain ⟨n,p,q,H,h⟩ := points_at hr (add_nonneg ha (mul_nonneg hc hL.1.2.le)) ht he
  exact ⟨L,n,p,q,H,hL.1.1,hL.1.2,h⟩

end
end Flagship.Containers.Routing.Precision
