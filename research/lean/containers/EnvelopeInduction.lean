import EnvelopeAverage

/-!
# Rank induction with no cumulative suppression error
-/
namespace Flagship.Containers.Routing.Envelope
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def factorAt (k : ℕ) : ℝ := 4-2*(1/2:ℝ)^k

theorem factor_pos (k : ℕ) : 1 ≤ factorAt k := by
  unfold factorAt
  linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=k)]

theorem factor_raise (h : s < k) :
    2*(1/2:ℝ)^k + factorAt s ≤ factorAt k := by
  have h₀ := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show s+1 ≤ k from h)
  rw [pow_succ] at h₀
  unfold factorAt;linarith

theorem descend (hp : 0 < p) (ht : p/2 ≤ t) (hu : p ≤ 1)
    (hq : 0 < q) (hv : 8192*q ≤ p) (ha : 262144*q ≤ a)
    (hM : 0 ≤ M) (plan : Expansion.Plan (512*M) k n)
    (hr : ranked H W k) (hb : t+n*a ≤ p) :
    ∃ G, Covers G H ∧
      min M (bill q G) ≤ factorAt k*(q/p)*debt H W (t+n*a) p ∅ := by
  have ha' : 0 ≤ a := by linarith
  induction plan generalizing H with
  | first =>
    obtain ⟨G,hg,hc⟩ := singleton hp ht hq.le hr
    refine ⟨G,hg,(min_le_right ..).trans ?_⟩
    simpa [show factorAt 1 = 3 by norm_num [factorAt]] using hc
  | @stride k s j n _ h₁ h₂ h₃ h₄ ih =>
    obtain ⟨G,hg,hmin⟩ := optimum hr.base q
    have hs := factor_pos s
    have h' : 0 ≤ factorAt s := by linarith
    let u := t+n*a
    have hu' : p/2 ≤ u := by unfold u;linarith [show 0 ≤ n*a by positivity]
    have hu₀ : 0 ≤ u := by linarith
    have he : t+((n+1:ℕ):ℝ)*a = a+u := by unfold u;push_cast;ring
    rw [he] at hb
    have hu'' : u ≤ p := by linarith
    have hb' := average hp hu' hu'' hu hq hv ha (by omega) h₂ hr h₃ h₄
    refine ⟨G,hg,?_⟩
    rw [he]
    refine (transfer hp hu₀ ha' hr.base
      (x:=min M (bill q G)) (b:=factorAt s*(q/p)) (by positivity) ?_ hb').trans ?_
    · intro X hx
      unfold charge
      split
      next =>
        obtain ⟨A,hA,hc⟩ := ih (low_rank H W X u p s) hu''
        refine Heredity.clip_add hq.le hmin (cover hx hA) (hc.trans ?_)
        exact mul_le_mul_of_nonneg_left (inherit_debt hp hu' hu'' hu hx W s) (by positivity)
      next hhigh =>
        rw [zero_add]
        have hd : M ≤ (q/p)*debt H W u p X := by
          refine le_trans (b:=(q/p)*(M*(p/q))) (by field_simp;exact le_rfl) ?_
          exact mul_le_mul_of_nonneg_left (le_of_not_ge hhigh) (by positivity)
        refine (min_le_left ..).trans (hd.trans ?_)
        rw [mul_assoc]
        exact le_mul_of_one_le_left (hM.trans hd) hs
    · have hd : 0 ≤ debt H W (a+u) p ∅ := loss_nn (by positivity) (by linarith) _ _ _
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (factor_raise h₁) (by positivity)) hd

end
end Flagship.Containers.Routing.Envelope
