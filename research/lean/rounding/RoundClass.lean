import RoundReturn
import RoundArithmetic

/-!
# A class captured in full pays for the negative changes
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def Captured (T : Finset V) (f : V → V) :=
  Pure T f ∧ (T.image f).card = 1

def extra (A : Graph V) (b : Finset V → ℝ) (T : Finset V) (f : V → V) :=
  if Captured T f then touch A b T else 0

theorem a_class (hc : Captured T f) (hu : u ∈ T) (hv : v ∈ T) : f u = f v := by
  obtain ⟨i,hi⟩ := card_eq_one.mp hc.2
  have he (x) (hx : x ∈ T) : f x ∈ ({i} : Finset V) := hi ▸ mem_image_of_mem f hx
  exact (mem_singleton.mp (he u hu)).trans (mem_singleton.mp (he v hv)).symm

theorem same_class (ht : Captured T f) (hu : Captured U f)
    (hv : v ∈ T) (hv' : v ∈ U) : T = U := by
  apply Subset.antisymm
  · exact fun _ hx => hu.1 v hv' _ (a_class ht hx hv)
  exact fun _ hx => ht.1 v hv _ (a_class hu hx hv')

theorem movement (ht : Critical A b T) (hb : ∀ S ∈ A, 0 ≤ b S) (hn : T.card = n)
    (hk : 0 < k) (hs : ∀ S ∈ A, S.card ≤ k) (f : V → V) :
    n * score k n T f ≤ totalChange k n A b T f + (k^2+2) * extra A b T f := by
  have ht' : 0 < T.card := card_pos.mpr ht.1
  have h₁ : 0 < n := hn ▸ ht'
  by_cases hp : Pure T f
  · have hx := gain hp hb hs n
    have he : score k n T f = level k n (T.image f).card := if_pos hp
    rw [he] at hx ⊢
    by_cases hl : (T.image f).card = 1
    · rw [hl,level_one] at hx ⊢
      rw [extra,if_pos (show Captured T f from ⟨hp,hl⟩)]
      have h₂ : 1 ≤ (T.card:ℝ) := by exact_mod_cast ht'
      have hc : 0 ≤ crossing A b T f := sum_nonneg fun _ h => by
        split <;> first | exact hb _ h | exact le_rfl
      have hd := mul_nonneg hc (level_nn k n (1-1))
      rw [←hn] at hx hd ⊢
      linarith [ht.2.1]
    rw [extra,if_neg (show ¬Captured T f from fun h => hl h.2),mul_zero,add_zero]
    have hl' : 2 ≤ (T.image f).card := by
      have := card_pos.mpr (ht.1.image f)
      omega
    obtain ⟨h₃,h₄⟩ := ht.split hb hl'
    exact (improvement hk h₁ hl' (card_image_le.trans hn.le) h₄
      (by rw [hn] at h₃; exact h₃.trans (sub_le_self _ (by positivity)))).trans hx
  have he : score k n T f = 0 := if_neg hp
  rw [extra,if_neg (show ¬Captured T f from fun h => hp h.1),he,mul_zero,mul_zero,add_zero]
  apply sum_nonneg
  intro S h
  exact mul_nonneg (hb S h) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sub_nonneg.mpr (he.le.trans (score_nn ..)))

end
end Flagship.Containers.Routing.Rounding
