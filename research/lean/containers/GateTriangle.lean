import GateRows

/-!
# A restriction excluding binary AND and OR representations
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

def wedge (P : Finset V → Prop) (S : Finset V) (x y z : V) :=
  P (insert x S) ∧ P (insert y S) ∧ P (insert z S) ∧
    ¬P (insert x (insert y S)) ∧ ¬P (insert x (insert z S)) ∧
    ¬P (insert y (insert z S))

variable {x y z : V}

private theorem split_bad (hp : Off U P) (hq : Off T Q)
    (hx : P (insert x S) ∧ Q (insert x S))
    (hy : P (insert y S) ∧ Q (insert y S))
    (he : ¬(P (insert x (insert y S)) ∧ Q (insert x (insert y S)))) :
    (x ∈ U ∧ y ∈ U) ∨ (x ∈ T ∧ y ∈ T) := by
  rcases not_and_or.mp he with h|h
  · left
    constructor
    · exact by_contradiction fun hn => h (by rw [hp x hn]; exact hy.1)
    exact by_contradiction fun hn => h (by rw [insert_comm,hp y hn]; exact hx.1)
  right
  constructor
  · exact by_contradiction fun hn => h (by rw [hq x hn]; exact hy.2)
  exact by_contradiction fun hn => h (by rw [insert_comm,hq y hn]; exact hx.2)

private theorem wedge_and (hp : Off U P) (hq : Off T Q) (hd : Disjoint U T)
    (h : wedge (fun X => P X ∧ Q X) S x y z) :
    wedge P S x y z ∨ wedge Q S x y z := by
  obtain ⟨hx,hy,hz,hxy,hxz,hyz⟩ := h
  rcases split_bad hp hq hx hy hxy with h|h
  · have nx := disjoint_left.mp hd h.1
    have ny := disjoint_left.mp hd h.2
    exact Or.inl ⟨hx.1,hy.1,hz.1,fun he => hxy ⟨he,by rw [hq x nx]; exact hy.2⟩,
      fun he => hxz ⟨he,by rw [hq x nx]; exact hz.2⟩,fun he => hyz ⟨he,by rw [hq y ny]; exact hz.2⟩⟩
  have nx := disjoint_right.mp hd h.1
  have ny := disjoint_right.mp hd h.2
  exact Or.inr ⟨hx.2,hy.2,hz.2,fun he => hxy ⟨by rw [hp x nx]; exact hy.1,he⟩,
    fun he => hxz ⟨by rw [hp x nx]; exact hz.1,he⟩,fun he => hyz ⟨by rw [hp y ny]; exact hz.1,he⟩⟩

private theorem wedge_or (hp : Off U P) (hq : Off T Q) (hd : Disjoint U T)
    (hp' : ReadTree P U r) (hq' : ReadTree Q T s)
    (h : wedge (fun X => P X ∨ Q X) S x y z) :
    wedge P S x y z ∨ wedge Q S x y z := by
  obtain ⟨hx,hy,hz,hxy,hxz,hyz⟩ := h
  by_cases h₁ : P S
  · by_cases h₂ : Q S
    · exfalso
      have miss (w u : V) (he : ¬(P (insert w (insert u S)) ∨ Q (insert w (insert u S)))) :
          w ∈ U → u ∉ U := by
        intro hw hu
        exact he (Or.inr (by rwa [hq w (disjoint_left.mp hd hw),hq u (disjoint_left.mp hd hu)]))
      by_cases hw : x ∈ U
      · exact hyz (Or.inl (by rwa [hp y (miss _ _ hxy hw),hp z (miss _ _ hxz hw)]))
      have h₃ : y ∈ U := by_contradiction fun hn => hxy (Or.inl (by rwa [hp x hw,hp y hn]))
      exact hxz (Or.inl (by rwa [hp x hw,hp z (miss _ _ hyz h₃)]))
    have hh (v) (hv : P (insert v S) ∨ Q (insert v S)) :=
      hv.resolve_right fun he => h₂ (hq'.down he (subset_insert _ _))
    exact Or.inl ⟨hh x hx,hh y hy,hh z hz,mt Or.inl hxy,mt Or.inl hxz,mt Or.inl hyz⟩
  have hh (v) (hv : P (insert v S) ∨ Q (insert v S)) :=
    hv.resolve_left fun he => h₁ (hp'.down he (subset_insert _ _))
  exact Or.inr ⟨hh x hx,hh y hy,hh z hz,mt Or.inr hxy,mt Or.inr hxz,mt Or.inr hyz⟩

theorem ReadTree.no_wedge (h : ReadTree P U r) : ¬ wedge P S x y z := by
  induction h with
  | leaf v =>
    intro hh
    obtain ⟨h₁,h₂,_,h₃,_⟩ := hh
    exact h₃ fun he => (mem_insert.mp he).elim (fun hh => h₁ (mem_insert.mpr (Or.inl hh))) h₂
  | both hp hq hd ih jh =>
    exact fun hh => (wedge_and hp.outside hq.outside hd hh).elim ih jh
  | any hp hq hd ih jh =>
    exact fun hh => (wedge_or hp.outside hq.outside hd hp hq hh).elim ih jh


end
end Flagship.Containers.Routing
