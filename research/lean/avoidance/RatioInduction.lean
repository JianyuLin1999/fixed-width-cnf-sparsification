import RatioAverage

/-!
# Rank induction with no cumulative suppression error
-/
namespace Flagship.Containers.Routing.RatioBound
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem clip_add (hq : 0 ≤ q) (hb : Heavy q (bill q G) H)
    (hA : Covers (B ∪ A) H) (hl : min M (bill q A) ≤ b) :
    min M (bill q G) ≤ bill q B + b := by
  rcases min_le_iff.mp hl with h|h
  · have hn : 0 ≤ bill q B := by
      rw [bill_sum]; exact sum_nonneg fun F _ => pow_nonneg hq _
    exact (min_le_left ..).trans (h.trans (le_add_of_nonneg_left hn))
  · exact (min_le_right ..).trans ((hb _ hA).trans ((subadd (fun _ => hq) _ _).trans
      (add_le_add le_rfl h)))

def factorAt (k : ℕ) : ℝ := 3-2*(1/2:ℝ)^k

theorem factor_pos {k : ℕ} (hk : 1 ≤ k) : 2 ≤ factorAt k := by
  unfold factorAt
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk
  norm_num at h
  linarith

theorem factor_raise (h : s < k) :
    2*(1/2:ℝ)^k + factorAt s ≤ factorAt k := by
  have h₀ := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show s+1 ≤ k from h)
  rw [pow_succ] at h₀
  unfold factorAt;linarith

theorem descend (hp : 0 < p) (ht : 3*p/4 ≤ t) (hu : p ≤ 1)
    (hq : 0 < q) (hv : 4096*q ≤ p) (ha : 1024*q ≤ a)
    (hM : 0 ≤ M) (plan : Expansion.Plan (3*M) k n)
    (hr : ranked H W k) (hb : t+n*a ≤ p) :
    ∃ G, Covers G H ∧
      min M (bill q G) ≤ factorAt k*(q/p)*debt H W (t+n*a) p ∅ := by
  have ha' : 0 ≤ a := by linarith
  induction plan generalizing H with
  | first =>
    obtain ⟨G,hg,hc⟩ := singleton hp ht hq.le hr
    refine ⟨G,hg,(min_le_right ..).trans ?_⟩
    simpa [show factorAt 1 = 2 by norm_num [factorAt]] using hc
  | @stride k s j n _ h₁ h₂ h₃ h₄ ih =>
    obtain ⟨G,hg,hmin⟩ := optimum hr.base q
    have hs := factor_pos (k:=s) (by omega)
    have h' : 0 ≤ factorAt s := by linarith
    let u := t+n*a
    have hu' : 3*p/4 ≤ u := by unfold u;linarith [show 0 ≤ n*a by positivity]
    have hu₀ : 0 ≤ u := by linarith
    have he : t+((n+1:ℕ):ℝ)*a = a+u := by unfold u;push_cast;ring
    rw [he] at hb
    have hu'' : u ≤ p := by linarith
    have hb' := average hp hu' hu'' hu hq hv ha h₂ hr h₃ h₄
    refine ⟨G,hg,?_⟩
    rw [he]
    refine (transfer hp hu₀ ha' hr.base
      (x:=min M (bill q G)) (b:=factorAt s*(q/p)) (by positivity) ?_ hb').trans ?_
    · intro X hx
      unfold charge
      split
      next =>
        obtain ⟨A,hA,hc⟩ := ih (low_rank H W X u p s) hu''
        refine clip_add hq.le hmin (cover hx hA) (hc.trans ?_)
        exact mul_le_mul_of_nonneg_left (inherit_debt hp hu' hu'' hu hx W s) (by positivity)
      next hhigh =>
        rw [zero_add]
        have hd : M/2 ≤ (q/p)*debt H W u p X := by
          refine le_trans (b:=(q/p)*((M/2)*(p/q))) (by field_simp;exact le_rfl) ?_
          exact mul_le_mul_of_nonneg_left (le_of_not_ge hhigh) (by positivity)
        refine (min_le_left ..).trans ?_
        rw [mul_assoc]
        linarith [mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ (q/p)*debt H W u p X)]
    · have hd : 0 ≤ debt H W (a+u) p ∅ := loss_nn (by positivity) (by linarith) _ _ _
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (factor_raise h₁) (by positivity)) hd

end
end Flagship.Containers.Routing.RatioBound
