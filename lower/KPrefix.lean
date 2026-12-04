import KPrefixPiece
import KMark
import KPrefixFaithful

/-! The one-piece lower bound and the exact cover consequence for concrete
marked orders and actual signed width-k CNFs on the original coordinates. -/
namespace ExactWidth.Prefix
open Finset Phase3.StandardModel Phase3.BlockOptions
open Phase9.LocalBarrier Phase9.MainBound
open scoped Classical
variable {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

theorem full_bound (k : ℕ) (hk : 2≤k) (H R : Finset (Finset V)) (G : Formula (Fin t × V))
    (edge : ∀ e∈H,e.card=k) (non : R.Nonempty) (nn : 0<(level (V:=V) k).card)
    (dense : (level (V:=V) k).card≤2*H.card)
    (budget : 4*G.card≤t*(level (V:=V) k).card)
    (wid : ∀ c∈G,c.card≤k) (sound : ∀ z,models G z → models (input t H) z)
    (β : ℝ) (bp : 0<β) (b1 : β≤1) (sample : Sample k R β) :
    ((accepted G R).card:ℝ) ≤ (R.card:ℝ)^t*β^((t:ℝ)/(24*k)) := by
  let : Nonempty (Mark.Colors k t) := ⟨fun _ => ⟨0,by omega⟩⟩
  exact full_bound_marked k hk Mark.order Mark.marked
    (fun m _ _ => Mark.order_lt m) (Mark.mark_mass k t hk) (Mark.event_mass k t hk)
    H R G edge non nn dense budget wid sound β bp b1 sample

/-- The same estimate directly on the finite set of genuine original-variable
Boolean assignments, eliminating even the zero-set-word representation. -/
theorem full_models_bound (k : ℕ) (hk : 2≤k) (H R : Finset (Finset V)) (G : Formula (Fin t × V))
    (edge : ∀ e∈H,e.card=k) (non : R.Nonempty) (nn : 0<(level (V:=V) k).card)
    (dense : (level (V:=V) k).card≤2*H.card)
    (budget : 4*G.card≤t*(level (V:=V) k).card)
    (wid : ∀ c∈G,c.card≤k) (sound : ∀ z,models G z → models (input t H) z)
    (β : ℝ) (bp : 0<β) (b1 : β≤1) (sample : Sample k R β) :
    (((assignments t R).filter (models G)).card:ℝ) ≤ ((assignments t R).card:ℝ)*β^((t:ℝ)/(24*k)) := by
  rw [models_card,assignments_card,Nat.cast_pow]
  exact full_bound k hk H R G edge non nn dense budget wid sound β bp b1 sample

theorem cover_size {I : Type*} [Fintype I] (k : ℕ) (hk : 2≤k) (H R : Finset (Finset V))
    (Gs : I → Formula (Fin t × V))
    (trip : ∀ e∈H,e.card=k) (non : R.Nonempty) (nn : 0<(level (V:=V) k).card)
    (dense : (level (V:=V) k).card≤2*H.card)
    (res : ∀ Z∈R,∀ e∈H,¬e⊆Z)
    (budget : ∀ a,4*(Gs a).card≤t*(level (V:=V) k).card)
    (wid : ∀ a,∀ c∈Gs a,c.card≤k)
    (cover : ∀ z,models (input t H) z ↔ ∃ a,models (Gs a) z)
    (β : ℝ) (bp : 0<β) (b1 : β≤1) (sample : Sample k R β) :
    1≤(Fintype.card I:ℝ)*β^((t:ℝ)/(24*k)) := by
  classical
  let pool := Fintype.piFinset (fun _ : Fin t => R)
  have inside : pool ⊆ univ.biUnion (fun a => accepted (Gs a) R) := by
    intro w hw
    have ok : models (input t H) (eval w) := (input_spec H _).2
      (fun i e he => res (w i) ((Fintype.mem_piFinset.mp hw) i) e he)
    obtain ⟨a,ha⟩ := (cover _).mp ok
    exact mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨hw,ha⟩⟩
  have allN := (card_le_card inside).trans card_biUnion_le
  rw [show pool.card=R.card^t from residual_size t R] at allN
  have allR : (R.card:ℝ)^t ≤ ∑ a : I,((accepted (Gs a) R).card:ℝ) := by exact_mod_cast allN
  have part (a : I) := full_bound k hk H R (Gs a) trip non nn dense (budget a) (wid a)
    (fun z hz => (cover z).2 ⟨a,hz⟩) β bp b1 sample
  have upper := allR.trans (sum_le_sum (fun a _ => part a))
  simp only [sum_const,card_univ,nsmul_eq_mul] at upper
  have rp : (0:ℝ)<R.card := by exact_mod_cast card_pos.mpr non
  apply le_of_mul_le_mul_left (a := (R.card:ℝ)^t) _ (pow_pos rp t)
  simpa only [mul_one,mul_left_comm,mul_assoc] using upper
end ExactWidth.Prefix
