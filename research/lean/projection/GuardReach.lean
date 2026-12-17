import GuardConflicts

/-!
# The tight-overlap graph of one block is connected
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}
variable {P : Finset (Finset (Var k d g w l))}

theorem reached (hk : 2 ≤ k) (hn : k ≤ Fintype.card (Var k d g w l))
    (hc : Closed (Places k d g w l) P)
    {j : Fin w} {z : Tag k d} {c : Fin l} (hx : Seen P k (headVar g j z c))
    (x : Var k d g w l) : Seen P k x ∧ ∃ y, Clash x y := by
  have hh := seen_pool hk hn hc hx
  rcases x with ⟨⟨a,b⟩ | ⟨p,_ | a⟩,c'⟩ | ⟨p,i⟩
  · have he := head_conflict g a b c' c ⟨0,by omega⟩
    exact ⟨propagate hk hn hc (hh _ c) he.flip,_,he⟩
  · exact ⟨hh p c',_,(option_conflict g j p c c').flip⟩
  · have he := option_conflict g a p c' c
    exact ⟨propagate hk hn hc (hh p c) he.flip,_,he⟩
  · have he := point_conflict (w:=w) p c i
    exact ⟨propagate hk hn hc (hh p c) he,_,he.flip⟩

theorem root_exists (hk : 2 ≤ k) (hw : 5 ≤ w) (hd : 1 ≤ d) (hg : 0 < g)
    (hl : 0 < l) (hn : k ≤ Fintype.card (Var k d g w l)) :
    ∃ E ∈ Places k d g w l, Spans (Places k d g w l) {E} := by
  have hp : 0 < (Mixing.diagonal k d).card := Nat.cast_pos.mp (Mixing.diagonal_pos hd k)
  obtain ⟨z,hz⟩ := card_pos.mp hp
  let x := headVar g (k:=k) (w:=w) (l:=l) ⟨0,by omega⟩ (⟨z,hz⟩ : Tag k d) ⟨0,hl⟩
  obtain ⟨E,hx,he,hE⟩ := solution_appears hk hg hl hn x
  refine ⟨E,mem_forbidden.mpr ⟨he,hE⟩,?_⟩
  intro P he' hc W hw'
  have hh : Seen P k x := ⟨E,he' (mem_singleton_self E),he,hx⟩
  have hw₀ := (mem_forbidden.mp hw').1
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨hs,y,hy⟩ := reached hk hn hc hh v
  exact enter hc (conflict hy) hs hk hw' hw₀ hv

end
end Robust.Guards
