import RareRow

/-!
# Independence of occupancy tests on the clone rows
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {L : Finset (V × Fin m)} {T : Graph (V × Fin m)}
  {J : V → Graph V} {K : V × Fin m → Graph (V × Fin m)}
  {t₀ : V → Fin m} {z : V × Fin m}

def inRow (L : Finset (V × Fin m)) (v : V) := L.filter (fun z => z.1 = v)

def crowded (W : Finset V) (L : Finset (V × Fin m)) : ℝ :=
  if ∀ v ∈ W, 2 ≤ (inRow L v).card then 1 else 0

theorem next_row (hv : v ∉ W) {D : Finset (V × Fin m)} (hL : L ⊆ W ×ˢ univ)
    (hD : D ⊆ {v} ×ˢ univ) :
    crowded (insert v W) (L ∪ D) = crowded W L * paired D := by
  have h₁ : inRow (L ∪ D) v = D := by
    ext z
    simp only [inRow,mem_filter,mem_union]
    constructor
    · rintro ⟨h,e⟩
      exact h.resolve_left (fun hz => hv (e ▸ (mem_product.mp (hL hz)).1))
    · exact fun hz => ⟨Or.inr hz,mem_singleton.mp (mem_product.mp (hD hz)).1⟩
  have h₂ (w : V) (hw : w ∈ W) : inRow (L ∪ D) w = inRow L w := by
    ext z
    simp only [inRow,mem_filter,mem_union]
    constructor
    · rintro ⟨h,e⟩
      refine ⟨h.resolve_right (fun hz => ?_),e⟩
      have hh := mem_singleton.mp (mem_product.mp (hD hz)).1
      exact hv (hh ▸ e.symm ▸ hw)
    · exact fun h => ⟨Or.inl h.1,h.2⟩
  have hh : (∀ w ∈ W, 2 ≤ (inRow (L ∪ D) w).card) ↔
      (∀ w ∈ W, 2 ≤ (inRow L w).card) :=
    forall_congr' fun w => forall_congr' fun hw => by rw [h₂ w hw]
  simp only [crowded,paired,forall_mem_insert,h₁,hh]
  split_ifs <;> norm_num <;> tauto

theorem all_pairs (W : Finset V) (m : ℕ) (a : ℝ) :
    law (W ×ˢ (univ : Finset (Fin m))) a (crowded W) =
      doubleRate a m ^ W.card := by
  induction W using Finset.induction_on with
  | empty =>
    have h₀ : crowded (∅ : Finset V) (m:=m) = fun _ => 1 := by funext X; simp [crowded]
    rw [h₀,law_const,card_empty,pow_zero]
  | @insert v W hv ih =>
    let U : Finset (Fin m) := univ
    have hd : Disjoint (W ×ˢ U) ({v} ×ˢ U) :=
      disjoint_product.mpr (Or.inl (by simpa using hv))
    rw [show insert v W = W ∪ {v} by rw [union_singleton],union_product,union_singleton,
      law_product (h := crowded (insert v W)) (f := crowded W) (g := paired)
        hd (fun _ hL _ hD => next_row hv hL hD),ih,at_most_one,
        card_product,card_singleton,one_mul,card_insert_of_notMem hv,pow_succ]
    simp [U]



end
end Flagship.Containers.Routing
