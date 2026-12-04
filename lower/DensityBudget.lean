import StandardModel

/-! Counting cells over all blocks with a single budget of output clauses. -/
namespace Phase3.DensityBudget
open Finset

/-- Each represented cell uses a distinct member of G. Each unrepresented
cell has a rejected label whose first component is that cell. -/
theorem total_loss {t : ℕ} {P J K : Type*} [Fintype P] (G : Finset K)
    (src : Fin t × P → K) (unique : Function.Injective src)
    (lost : Fin t → Finset (P × J))
    (reject : ∀ i p, src (i,p) ∉ G → ∃ j, (p,j) ∈ lost i) :
    t * Fintype.card P ≤ G.card + ∑ i, (lost i).card := by
  classical
  let paid (i : Fin t) := Finset.univ.filter (fun p : P => src (i,p) ∈ G)
  let absent (i : Fin t) := Finset.univ.filter (fun p : P => src (i,p) ∉ G)
  let embed (a : (i : Fin t) × ↥(paid i)) : ↥G :=
    ⟨src (a.1,a.2.1), (Finset.mem_filter.mp a.2.2).2⟩
  have inj : Function.Injective embed := by
    rintro ⟨i,⟨p,hp⟩⟩ ⟨j,⟨q,hq⟩⟩ eq
    have ep : (i,p) = (j,q) := unique (congrArg Subtype.val eq)
    cases ep
    rfl
  have budget : ∑ i, (paid i).card ≤ G.card := by
    simpa [Fintype.card_sigma] using Fintype.card_le_of_injective embed inj
  have each (i : Fin t) : Fintype.card P ≤ (paid i).card + (lost i).card := by
    have witness (p : ↥(absent i)) := reject i p.1 (Finset.mem_filter.mp p.2).2
    let f (p : ↥(absent i)) : ↥(lost i) :=
      ⟨(p.1,Classical.choose (witness p)),Classical.choose_spec (witness p)⟩
    have le := Finset.card_le_card_of_injective (f := f)
      (fun a b eq => Subtype.ext (congrArg (fun z : ↥(lost i) => z.val.1) eq))
    have part : (paid i).card + (absent i).card = Fintype.card P :=
      Finset.card_filter_add_card_filter_not _
    omega
  have add := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib] at add
  exact (by simpa using add : t * Fintype.card P ≤ _).trans (Nat.add_le_add_right budget _)

end Phase3.DensityBudget
