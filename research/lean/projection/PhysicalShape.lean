import FixedFamily

/-!
# Specializing the incidence construction to dual-row blocks
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

open Robust.Cube

abbrev cell (k r w : ℕ) := Var r (dim k w) (choices (dim k w) k) w (copies (dim k w) k)
abbrev labels (k r w : ℕ) := Core r (dim k w) (choices (dim k w) k)
def widthUnit (k w : ℕ) := height (dim k w) k
def step (k : ℕ) := 18*(k+1)*(16*k+2)
def unitRatio (k : ℕ) : ℕ := 2^step k

theorem unit_power (k w : ℕ) : widthUnit k w = 2^(step k*(w+1)) := by
  rw [widthUnit,height,fieldSize,← pow_mul,dim,Mixing.rank,step]
  congr 1
  ring

theorem unit_next (k w : ℕ) : widthUnit k (w+1) = unitRatio k*widthUnit k w := by
  rw [unit_power,unit_power,unitRatio,← pow_add]
  congr 1
  ring

theorem unit_ge (k w : ℕ) : w+1 ≤ widthUnit k w := by
  rw [unit_power]
  have hs : 0 < step k := by unfold step; positivity
  exact (Nat.le_mul_of_pos_left _ hs).trans Nat.lt_two_pow_self.le

theorem log_unit (k w : ℕ) :
    Real.log (widthUnit k w) = (step k:ℝ)*(w+1)*Real.log 2 := by
  rw [unit_power,Nat.cast_pow,Real.log_pow]
  push_cast
  rfl

theorem Shape.wires (h : Shape r d w k) (hk : 2 ≤ k) :
    Wires k r (device r d (choices d k) w (copies d k) k) coreSet := by
  have hs : k ≤ height d k := by
    have hb := h.big.2.1
    exact (Nat.le_of_succ_le hb).trans (Nat.le_self_pow (by omega) _)
  exact ⟨base_uniform hk,base_appears h.rpos (choices_pos _ _) (copies_pos _ _) hk
    (hs.trans h.visible_ge),core_size,fun _ _ => label_iff⟩

theorem Shape.enough (h : Shape r d w k) :
    w ≤ Fintype.card (Core r d (choices d k)) := by
  have ht := h.slots
  obtain ⟨z,hz⟩ := plans_nonempty h.fit (by omega)
  have hi : Function.Injective (fun i => (z i, fun _ : Fin r => (⟨0,choices_pos d k⟩ : Fin (choices d k)))) :=
    fun _ _ h' => plan_inj h.rpos hz (congrArg Prod.fst h')
  exact (Fintype.card_fin w).symm.trans_le (Fintype.card_le_of_injective _ hi)

theorem Shape.inhabited (h : Shape r d w k) :
    Nonempty (Core r d (choices d k)) :=
  Fintype.card_pos_iff.mp (lt_of_lt_of_le (by have := h.slots; omega) h.enough)

theorem label_bits (h : Shape r (dim k w) w k) :
    Real.log (size (labels k r w)) ≤ (2*k*step k:ℝ)*w := by
  have hw : 1 ≤ (w:ℝ) := by exact_mod_cast (by have := h.slots; omega : 1 ≤ w)
  have hr : (r:ℝ) ≤ k := by exact_mod_cast h.width
  have hl : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let : Nonempty (labels k r w) := h.inhabited
  have hc : size (labels k r w) ≤ (widthUnit k w:ℝ)^r := by
    rw [size,widthUnit]
    exact_mod_cast cores_le _ _ _
  refine (Real.log_le_log (size_pos _) hc).trans ?_
  rw [Real.log_pow,log_unit]
  have hh := mul_le_of_le_one_right (by positivity : 0 ≤ (step k:ℝ)*(w+1)) hl
  have hh' := mul_le_mul_of_nonneg_left (show (w:ℝ)+1 ≤ 2*w by linarith) (Nat.cast_nonneg (α:=ℝ) (step k))
  linarith only [mul_le_mul_of_nonneg_left (hh.trans hh') (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 2*(step k:ℝ)*w)]

end
end Robust.Design
