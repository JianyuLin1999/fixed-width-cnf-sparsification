import KeepTicket

/-!
# Conditional product measures on adjacent cardinalities
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def ticketWeight (q : V → ℝ) (a : Ticket V) :=
  product q a.1.1 * product q a.1.2 / ((a.1.1 \ a.1.2).card:ℝ)

theorem flip_weight {a : Ticket V} (h : a ∈ tickets W j) (q : V → ℝ) :
    ticketWeight q (flipTicket a) = ticketWeight q a := by
  obtain ⟨⟨R,S⟩,v⟩ := a
  obtain ⟨⟨_,hr⟩,⟨_,hs⟩,hv,hn⟩ := ticket_mem.mp h
  have hsd : insert v S \ R.erase v = insert v (S \ R) := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_erase]
    by_cases hi : i = v <;> simp [hi]
  have hc : v ∉ S \ R := fun h => hn (mem_sdiff.mp h).1
  simp only [ticketWeight,flipTicket,hsd,card_insert_of_notMem hc,←ticket_count hr hs]
  have he : product q (R.erase v) * q v = product q R := prod_erase_mul R q hv
  rw [←he,show product q (insert v S) = q v * product q S from prod_insert hn]
  ring

theorem ticket_mean (W : Finset V) (j : ℕ) (q : V → ℝ) (b g : Finset V → ℝ) :
    (∑ a ∈ tickets W j, ticketWeight q a * (b a.1.1 * g a.1.2)) =
    (∑ R ∈ W.powersetCard (j+1), product q R * b R) *
      ∑ S ∈ W.powersetCard j, product q S * g S := by
  rw [tickets,sum_sigma,sum_product,sum_mul]
  refine sum_congr rfl fun R hr => ?_
  rw [mul_sum]
  refine sum_congr rfl fun S hs => ?_
  have h := ticket_count (mem_powersetCard.mp hr).2 (mem_powersetCard.mp hs).2
  have hh : (0:ℝ) < (R \ S).card := by rw [h]; positivity
  simp only [ticketWeight,sum_const,nsmul_eq_mul]
  field_simp

theorem swap_total (W : Finset V) (j : ℕ) (q : V → ℝ) (b : Finset V → ℝ) :
    (∑ a ∈ tickets W j, ticketWeight q a * b a.1.1) =
    ∑ a ∈ tickets W j, ticketWeight q a * b (insert a.2 a.1.2) := by
  refine sum_bij' (fun a _ => flipTicket a) (fun a _ => flipTicket a)
    (fun _ h => flip_good h) (fun _ h => flip_good h) (fun _ h => flip_back h)
    (fun _ h => flip_back h) ?_
  intro a h
  change _ = ticketWeight q (flipTicket a) * b (flipTicket (flipTicket a)).1.1
  rw [flip_back h,flip_weight h]

end
end Flagship.Containers.Routing.Persistence
