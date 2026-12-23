import KeepMaximal

/-!
# An involution between two consecutive layers of a product measure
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

abbrev Ticket (V : Type*) := Σ _ : Finset V × Finset V, V

def tickets (W : Finset V) (j : ℕ) : Finset (Ticket V) :=
  (W.powersetCard (j+1) ×ˢ W.powersetCard j).sigma fun a => a.1 \ a.2

theorem ticket_mem : (⟨(R,S),v⟩ : Ticket V) ∈ tickets W j ↔
    (R ⊆ W ∧ R.card = j+1) ∧ (S ⊆ W ∧ S.card = j) ∧ v ∈ R ∧ v ∉ S := by
  simp only [tickets,mem_sigma,mem_product,mem_powersetCard,mem_sdiff,and_assoc]

def flipTicket (a : Ticket V) : Ticket V :=
  ⟨(insert a.2 a.1.2,a.1.1.erase a.2),a.2⟩

theorem flip_good {a : Ticket V} (h : a ∈ tickets W j) : flipTicket a ∈ tickets W j := by
  obtain ⟨⟨R,S⟩,v⟩ := a
  obtain ⟨⟨hr,hc⟩,⟨hs,hd⟩,hv,hn⟩ := ticket_mem.mp h
  exact ticket_mem.mpr ⟨⟨insert_subset (hr hv) hs,by rw [card_insert_of_notMem hn,hd]⟩,
    ⟨(erase_subset ..).trans hr,by rw [card_erase_of_mem hv,hc,Nat.add_sub_cancel]⟩,
    mem_insert_self ..,notMem_erase v R⟩

theorem flip_back {a : Ticket V} (h : a ∈ tickets W j) : flipTicket (flipTicket a) = a := by
  obtain ⟨⟨R,S⟩,v⟩ := a
  obtain ⟨_,_,hv,hn⟩ := ticket_mem.mp h
  simp [flipTicket,insert_erase hv,erase_insert hn]

theorem ticket_count (hr : R.card = j+1) (hs : S.card = j) :
    (R \ S).card = (S \ R).card + 1 := by
  have h₁ := card_sdiff_add_card_inter R S
  have h₂ := card_sdiff_add_card_inter S R
  rw [inter_comm] at h₂
  omega

end
end Flagship.Containers.Routing.Persistence
