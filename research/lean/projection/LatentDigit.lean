import LatentProducts

/-!
# A uniform digit and a weighted mask give uniform letters
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}


def reveal (y : Digit k g) (B : Finset (Fin k)) : Letter k g :=
  fun i => if i ∈ B then some (y i) else none

def used (x : Letter k g) := univ.filter fun i => x i ≠ none

theorem reveal_eq (y : Digit k g) (B : Finset (Fin k)) (x : Letter k g) :
    reveal y B = x ↔ B = used x ∧ ∀ i ∈ B, x i = some (y i) := by
  constructor
  · rintro rfl
    refine ⟨?_,fun i hi => by simp [reveal,hi]⟩
    ext i
    by_cases hi : i ∈ B <;> simp [used,reveal,hi]
  rintro ⟨rfl,h⟩
  ext i
  by_cases hi : i ∈ used x
  · simp [reveal,hi,h i hi]
  have hn : x i = none := by simpa [used] using hi
  simp [reveal,hi,hn]

def digitFee (k g : ℕ) := norm k g/(g:ℝ)^k

theorem reveal_count (x : Letter k g) :
    (∑ y : Digit k g, if ∀ i ∈ used x, x i = some (y i) then (1:ℝ) else 0) *
      (g:ℝ)^(used x).card = (g:ℝ)^k := by
  let f := fun (i : Fin k) (j : Fin g) => if i ∈ used x → x i = some j then (1:ℝ) else 0
  have h (i : Fin k) : (∑ j, f i j)*(if i ∈ used x then (g:ℝ) else 1) = g := by
    by_cases hi : i ∈ used x
    · have hh := (mem_filter.mp hi).2
      obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hh
      simp [f,hi,ha]
    simp [f,hi]
  have hh := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => h i)
  rw [prod_mul_distrib,prod_ite_mem _ _ (fun _ => (g:ℝ)),univ_inter,
    prod_const,prod_const,Fintype.prod_sum,card_univ,Fintype.card_fin] at hh
  simp only [f,Fintype.prod_boole] at hh
  refine Eq.trans ?_ hh
  congr 1
  exact sum_congr rfl fun _ _ => by split <;> simp_all only

theorem reveal_rule (hk : 0 < k) (hg : 1 ≤ g) :
    Renders univ (fun _ => digitFee k g) (fun _ => pay g) reveal
      (univ : Finset (Letter k g)) := by
  intro x
  rw [if_pos (mem_univ x),rule,← mul_sum]
  have ht (y : Digit k g) :
      (∑ B, if reveal y B = x then pay g B else 0) =
        (if ∀ i ∈ used x, x i = some (y i) then (1:ℝ) else 0)*pay g (used x) := by
    rw [sum_eq_single (used x)]
    · simp [reveal_eq,ite_mul]
    · intro B _ h
      simp [reveal_eq,h]
    simp
  simp_rw [ht]
  rw [← sum_mul,pay,← mul_div_assoc,reveal_count,digitFee]
  rw [div_mul_div_cancel₀ (by positivity),div_self (norm_pos hk _).ne']

end
end Robust.Explicit
