import TileInformation
import BudgetPrice

/-!
# Every cheap exact projection determines its whole input, also with arbitrary witness types
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
open ProjectedDictionary

theorem surprise_bits (hp : 0 < p) (ho : p < 1) (he : 0 < η) :
    (bitLaw p hp ho).Surprise (entropy p) η := by
  apply Law.surprise _ _ he
  · intro x;cases x <;> simp [bitLaw,Law.coin,hp,ho]
  rw [bitLaw,Law.toss]
  simp [entropy,Law.coin]

omit [DecidableEq X] in
theorem family_mass (μ : Law X) (P : X → Prop) [DecidablePred P]
    (ha : ((univ.filter P).card:ℝ) ≤ exp a) (hh : μ.Pr (fun x => exp c < μ.mass x) ≤ q) :
    μ.Pr P ≤ q + exp (a+c) := by
  let Q := fun x => exp c < μ.mass x
  have ht : μ.Pr (fun x => P x ∧ ¬Q x) ≤ exp (a+c) := by
    rw [Law.pr_fin,exp_add]
    have he : (univ.filter fun x => P x ∧ ¬Q x) ⊆ univ.filter P :=
      fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card he)).trans ha) (exp_pos _).le)
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun _ h => le_of_not_gt (mem_filter.mp h).2.2
  apply le_trans _ ((μ.pr_union Q (fun x => P x ∧ ¬Q x)).trans (add_le_add hh ht))
  exact μ.pr_le fun _ h => or_iff_not_imp_left.mpr (fun hn => ⟨h,hn⟩)

def Cheap (b m : ℕ) (x : Edge n k → Bool) :=
  ∃ (Y : Type) (F : CNF (Fin n ⊕ Y)), Width F k ∧ F.card ≤ m ∧
    (Flagship.Projected.active F).card ≤ b ∧ Proj F = {y | Sat (formula x) y}

theorem raw_input_injective : Injective (host (n:=n) (k:=k)) := by
  intro x y h
  ext e
  have ha : e ∈ host x ↔ e ∈ host y := by rw [h]
  simpa [host] using ha

theorem catalogue_mem {x : Edge n k → Bool} (h : Cheap b m x) :
    solutions (edges n k) (host x) ∈ Budget.catalogue n b k m := by
  obtain ⟨Y,F,hF,hf,ha,he⟩ := h
  have hs : points (Proj F) = solutions (edges n k) (host x) := by
    ext u
    rw [mem_points,he]
    exact input_sat _ u
  exact mem_image.mpr ⟨Proj F,book_mem hF hf ha,hs⟩

theorem cheap_count (n k b m : ℕ) :
    (univ.filter (Cheap (n:=n) (k:=k) b m)).card ≤ (Budget.catalogue n b k m).card := by
  apply card_le_card_of_injOn (fun x => solutions (edges n k) (host x))
  · exact fun _ hx => catalogue_mem (mem_filter.mp hx).2
  exact ((ExactDictionary.host_injective n k).comp raw_input_injective).injOn

end
end Typical.Boxes
