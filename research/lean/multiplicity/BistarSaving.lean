import BistarRepeat
import ParitySharp

/-!
# Finite bounds on the largest saving possible in a partition
-/
namespace Flagship.Binary.Stars.Repetition
open Finset Function Rate Multiplicity
open scoped Classical
noncomputable section
variable {n m k b t u s r i j : ℕ} {G : CNF n} {A : Assignment n}
variable {F : Fin i → CNF (t*b)} {H : Fin j → CNF (u*b)}
local notation "place" => Multiplicity.pos
open Filter Topology Real

def possible (t b : ℕ) := (Iic (t*b)).filter fun s => 1 ∈ prices t b s

theorem room (t b : ℕ) : (possible t b).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_Iic.mpr (Nat.zero_le _),(Boxes.points t b).partition⟩⟩

def saving (t b : ℕ) := (possible t b).max' (room t b)

theorem maximum (t b : ℕ) : IsGreatest {s | 1 ∈ prices t b s} (saving t b) := by
  refine ⟨(mem_filter.mp (max'_mem _ (room t b))).2,?_⟩
  intro s hs
  change 1 ∈ prices t b s at hs
  apply le_max'
  refine mem_filter.mpr ⟨mem_Iic.mpr ?_,hs⟩
  obtain ⟨m,F,hf,_⟩ := hs
  have ha := legal (fun _ : Fin t => (none : Option (Fin b)))
  rw [←hf.exact_cover] at ha
  obtain ⟨i,_⟩ := ha
  exact (Nat.le_add_left _ _).trans (hf.budget i)

def gap (b : ℕ) := log ((b:ℝ)+1) - log ((b:ℝ)-1)

theorem compare (hb : 2 ≤ b) :
    2/((b:ℝ)+1) ≤ gap b ∧ gap b ≤ 2/((b:ℝ)-1) := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b:ℝ)-1 := by linarith
  have hq : 0 < (b:ℝ)+1 := by positivity
  have h₁ := log_le_sub_one_of_pos (div_pos hp hq)
  have h₂ := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hp.ne' hq.ne'] at h₁
  rw [log_div hq.ne' hp.ne'] at h₂
  unfold gap
  constructor
  · have he : ((b:ℝ)-1)/((b:ℝ)+1)-1 = -(2/((b:ℝ)+1)) := by field_simp; ring
    linarith
  have he : ((b:ℝ)+1)/((b:ℝ)-1)-1 = 2/((b:ℝ)-1) := by field_simp; ring
  linarith

theorem parity_log (hb : 2 ≤ b) :
    (3:ℝ)^s * |1-(b:ℝ)|^t ≤ ((b:ℝ)+1)^t ↔ s * log 3 ≤ t * gap b := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b:ℝ)-1 := by linarith
  rw [abs_sub_comm,abs_of_pos hp,←log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,gap]
  constructor <;> intro <;> linarith

theorem top (hb : 2 ≤ b) (t : ℕ) :
    (saving t b:ℝ)*log 3 ≤ t*(2/((b:ℝ)-1)) := by
  obtain ⟨m,F,hf,hl⟩ := (maximum t b).1
  exact ((parity_log hb).mp (Parity.disjoint hf hl)).trans
    (mul_le_mul_of_nonneg_left (compare hb).2 (Nat.cast_nonneg _))

def unit (b : ℕ) := ⌈(((b:ℝ)+1)*log 3)/2⌉₊

theorem unit_pos (b : ℕ) : 0 < unit b := by
  have hh : 0 < log 3 := log_pos (by norm_num)
  exact Nat.ceil_pos.mpr (by positivity)

theorem lower (hb : 2 ≤ b) (t : ℕ) : t/unit b ≤ saving t b := by
  apply (maximum t b).2
  refine repeat_bound ?_ t
  rw [Balance.partition_test]
  apply (show 3 * |1-(b:ℝ)|^(unit b) ≤ ((b:ℝ)+1)^(unit b) ↔
    log 3 ≤ unit b * gap b from by simpa using parity_log (t:=unit b) (s:=1) hb).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (compare hb).1 (Nat.cast_nonneg _))
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  have hh : ((b:ℝ)+1)*log 3/2 ≤ unit b := Nat.le_ceil _
  linarith

end
end Flagship.Binary.Stars.Repetition
