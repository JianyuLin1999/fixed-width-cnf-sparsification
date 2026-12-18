import OverlapRooms

/-!
# Two different legal fillings force the corresponding original positive pair
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}

def fill (w : Pattern t b) (u : Fin t) (a : Fin b) :=
  read (update w u (some a))

def both (w : Pattern t b) (u : Fin t) (a d : Fin b) : Assignment (t*b) :=
  fun j => if j = pos u a ∨ j = pos u d then false else read w j

theorem both_swap : both w u a d = both w u d a := by
  funext j
  simp only [both, or_comm]

theorem different (hw : w u = none) (l : Fin (t*b) × Bool) (h : fill w u d l.1 = l.2)
    (h' : both w u a d l.1 ≠ l.2) : l = (pos u a,true) := by
  obtain ⟨j,f⟩ := l
  obtain ⟨v,e,rfl⟩ := positions j
  change fill w u d (pos v e) = f at h
  change both w u a d (pos v e) ≠ f at h'
  by_cases hv : v = u
  · subst v
    by_cases hd : e = d
    · subst e
      have he : f = false := h.symm.trans (by simp [fill])
      exact (h' (by simp [both,he])).elim
    have he : f = true := h.symm.trans (by simp [fill,Ne.symm hd])
    by_cases ha : e = a
    · simp [ha,he]
    have hx : both w u a d (pos u e) = true := by simp [both,ha,hd,hw]
    exact (h' (hx.trans he.symm)).elim
  exfalso
  apply h'
  simpa [both,hv,fill,read,pos,Function.update_of_ne hv] using h

def options (G : CNF (t*b)) (w : Pattern t b) (u : Fin t) :=
  univ.filter fun a : Fin b => fill w u a ∈ sol G

theorem force_pair (hg : sol G ⊆ sol (blocks t b)) (hb : width 2 G) (hw : w u = none)
    (ha : a ∈ options G w u) (hd : d ∈ options G w u) (he : a ≠ d) :
    edge u a d ∈ G := by
  have hn : both w u a d ∉ sol G := by
    intro h
    exact he (at_most.mp (hg h) u a d (by simp [both]) (by simp [both]))
  simp only [sol,Set.mem_ofPred_eq] at hn
  push Not at hn
  obtain ⟨c,hc,h⟩ := hn
  obtain ⟨l,hl,hs⟩ := (mem_filter.mp hd).2 c hc
  obtain ⟨k,hk,hr⟩ := (mem_filter.mp ha).2 c hc
  have h₁ := different hw l hs (h l hl)
  have h₂ := different (a:=d) hw k hr (by rw [both_swap]; exact h k hk)
  have h₃ : edge u a d ⊆ c := by
    rw [edge,insert_subset_iff,singleton_subset_iff]
    exact ⟨h₁ ▸ hl,h₂ ▸ hk⟩
  have he' : (edge u a d).card = 2 := card_pair (by simp [he])
  exact eq_of_subset_of_card_le h₃ ((hb c hc).trans_eq he'.symm) ▸ hc

end
end Flagship.Binary.Multiplicity
