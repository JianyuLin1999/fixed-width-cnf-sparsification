import CoreBoundary

/-!
# Local estimates at the intensity with a small boundary
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound
theorem Interior.gain (hk : Interior K W p t) (hp : 0 ≤ p) (h : Refines W A K) :
    stay K A W t * Real.exp ((p/8)*((blocked A W ∅ \ blocked K W ∅).card:ℝ)) ≤
    stay K A W (p/8) ^ 2 := by
  by_cases ha : Legal A ∅
  · have hi := hk.prefer A ha h
    rw [←stay_exp (by linarith [hk.first]) hk.base.empty_ok ha,←stay_exp (by positivity) hk.base.empty_ok ha,
      card_sdiff_of_subset h.blocks,Nat.cast_sub (card_le_card h.blocks),
      sq,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    unfold price at hi
    linarith
  · rw [stay,Z_zero ha,zero_div,zero_mul]
    exact sq_nonneg _

theorem Interior.monotone (hk : Interior K W p t) (hp : 0 ≤ p) (h : Refines W A K) :
    stay K A W t ≤ stay K A W (p/8) := by
  have hu : 0 ≤ p/8 := by positivity
  exact (le_mul_of_one_le_right (stay_min (by linarith [hk.first]) _ _ _)
    (Real.one_le_exp_iff.mpr (by positivity))).trans
    ((hk.gain hp h).trans (pow_le_of_le_one (stay_min hu _ _ _)
      (h.stay_max hu hk.base.empty_ok) (by decide)))

theorem Interior.admit_lower (hk : Interior K W p t) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : X ⊆ W) :
    (1/8:ℝ)^X.card * admission K W (p/8) X ≤ admission K W t X := by
  have ha : Refines W (insert X K) K :=
    fun _ _ h E he => h E (mem_insert_of_mem he)
  have ht : 0 < t := by linarith [hk.first]
  have hc := chance_pos ht
  have hc' : 1/8 * chance t ≤ chance (p/8) := by
    have h₀ := (chance_ratio hp (t := p) (by linarith) le_rfl hp').2
    have h₁ : chance t ≤ chance p :=
      sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hk.last)) _
    have h₂ : chance (p/4) ≤ 2*chance (p/8) := by
      unfold chance
      rw [show -(p/4) = -(p/8) + -(p/8) by ring,Real.exp_add]
      linarith [sq_nonneg (1-Real.exp (-(p/8)))]
    linarith
  have hu : 0 ≤ p/8 := by positivity
  refine le_of_mul_le_mul_left ?_ (pow_pos hc X.card)
  rw [←mul_assoc,←mul_pow,mul_comm (chance t)]
  calc
    _ ≤ chance (p/8) ^ X.card * admission K W (p/8) X :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc' _)
        (div_nonneg (Z_nonneg hu _ _ _) (Z_nonneg hu _ _ _))
    _ ≤ _ := by
      rw [admit_eq hu hk.base.empty_ok hx,admit_eq ht.le hk.base.empty_ok hx]
      exact sub_le_sub_left (hk.monotone hp.le ha) _

theorem Interior.admit_upper (hk : Interior K W p t) (hp : 0 ≤ p) (X : Finset V) :
    admission K W t X * Real.exp ((p/8)*(newBlocks K W X).card) ≤
    admission K W (p/8) X ^ 2 := by
  have hi : Refines W (residual K X W) K :=
    fun Y hy ha => ((residual_legal hy).mp ha).mono subset_union_right
  have he : blocked (residual K X W) W ∅ = blocked K W X := by
    ext v
    simp only [blocked,mem_filter]
    exact and_congr_right fun hv => by
      rw [residual_legal (insert_subset hv (empty_subset W)),union_insert,union_empty]
  have h := hk.gain hp hi
  rw [stay,stay,he,residual_Z,residual_Z] at h
  exact h

theorem Interior.admit_low (hk : Interior K W p t) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : X ⊆ W) (hl : Legal K X) :
    (1/8:ℝ)^X.card * Real.exp ((p/8)*(newBlocks K W X).card) ≤ admission K W (p/8) X := by
  refine le_of_mul_le_mul_right ?_ (admit_min (by positivity : 0 ≤ p/8) hl W)
  rw [mul_right_comm,←sq]
  exact (mul_le_mul_of_nonneg_right (hk.admit_lower hp hp' hx)
    (Real.exp_pos _).le).trans (hk.admit_upper hp.le X)

theorem Interior.admit_full (hk : Interior K W p t) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : X ⊆ W) (hl : Legal K X) :
    (1/64:ℝ)^X.card * Real.exp ((p/8)*(newBlocks K W X).card) ≤ admission K W t X := by
  rw [show (1/64:ℝ)=1/8*(1/8) by norm_num,mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hk.admit_low hp hp' hx hl)
    (by positivity)).trans (hk.admit_lower hp hp' hx)

theorem Interior.local_bound (hk : Interior K W p t) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : X ⊆ W) (hl : Legal K X) :
    p * (newBlocks K W X).card ≤ 8 * X.card * Real.log 8 := by
  have hh := (hk.admit_low hp hp' hx hl).trans
    (admit_max (by positivity) hk.base.empty_ok W X)
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one,
    ←Real.exp_log (by positivity : (0:ℝ)<8^X.card),Real.log_pow,Real.exp_le_exp] at hh
  linarith

end
end Flagship.Containers.Routing.Regular
