import PivotJoin

/-!
# Assembling a spanning copy, including a vanishing remainder
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {M N R : Host n}


theorem any_size (hd : 0 < d) (ha : abundant G d (n%d))
    (hm : m + t*d = n) : ∃ W, available G d W ∧ W.card = m := by
  obtain ⟨U,⟨M,hM,rfl⟩,hc⟩ := abundant_some (Nat.mod_le ..) ha
  have hs : n%d ≤ m := by rw [←hm,Nat.add_mul_mod_self_right];exact Nat.mod_le ..
  have h := holes_size hM.1
  exact release hM (Nat.le_of_mul_le_mul_right (by omega) hd) hm

theorem empty_place (hu : U.card = 0) (hv : vertices F ⊆ U) (hF : F ⊆ pairs n)
    (A : Host n) (W : Finset (Fin n)) :
    ∃ l, EmbedsOn F A U W l := by
  have h : F = ∅ := by
    by_contra hn
    have := (vertex_two (nonempty_iff_ne_empty.mpr hn) hF).trans (card_le_card hv)
    omega
  rw [card_eq_zero.mp hu,h]
  exact ⟨id,by simp [EmbedsOn,respects]⟩

def possible (n d m : ℕ) : Prop := 0 < m ∧ ∃ t, m + t*d = n

theorem combine (ha : abundant G (Δ+1) (n%(Δ+1)))
    (hf : ∀ m, possible n (Δ+1) m → Fills G A (Δ+1) Δ (rho (Δ+1)) m) :
    AllDegree (G ∪ A) Δ := by
  intro H hh hd
  let M := cliques H (Δ+1)
  let m := (holes M).card
  let F := residue H (Δ+1)
  have ht : Tiles H (Δ+1) M := clique_tiles hd
  have hm : m + M.card * (Δ+1) = n := holes_size ht.1
  have hs : F ⊆ pairs n := (residue_sub ..).trans hh
  have hv : vertices F ⊆ holes M := residue_on hh hd
  have h : ∃ W, available G (Δ+1) W ∧ W.card = m ∧
      ∃ l, EmbedsOn F A (holes M) W l := by
    by_cases hx : 0 < m
    · exact place_residue hx rfl (hf m ⟨hx,M.card,hm⟩) hs
        (deg_subset hd (residue_sub ..)) (residue_gap hh hd) hv
    obtain ⟨W,hW,hc⟩ := any_size (Nat.succ_pos _) ha hm
    exact ⟨W,hW,hc,empty_place (Nat.eq_zero_of_not_pos hx) hv hs A W⟩
  obtain ⟨W,⟨N,hN,rfl⟩,hc,l,hl⟩ := h
  exact join_copies (Nat.succ_pos _) ht hN hc.symm hv hl

end
end Flagship.Containers.Routing.Universality.Pivot
