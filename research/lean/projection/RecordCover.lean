import ShortCover

/-!
# A fixed dictionary of short formulas with a set of forbidden literals
-/
namespace Robust.Wide
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {V : Type} {n k w p a u v : ℕ} {s x b δ : ℝ}


variable {Y : Type} {z : ℝ}

theorem usable_cap (F : CNF (Fin n ⊕ Y)) : usable F ≤ F.card-1 := by
  unfold usable
  split
  · omega
  exact min_le_right _ _

theorem normalize (F : CNF (Fin n ⊕ Y)) :
    ∃ G : CNF (Fin n ⊕ Fin (usable F)), G.card ≤ F.card ∧ Proj G = Proj F := by
  let c := F.biUnion id
  have ht : 2 ≤ c.card+2 := by omega
  have hw : Width F (c.card+2) := by
    intro C hc
    have h : C ⊆ c := fun _ hl => mem_biUnion.mpr ⟨C,hc,hl⟩
    have := card_le_card h
    omega
  have h₀ := usable_mem ht hw
  rw [book,min_eq_left (usable_cap _),dictionary] at h₀
  obtain ⟨G,hG,he⟩ := mem_image.mp h₀
  exact ⟨G,(mem_small.mp hG).2,he⟩

def result (R : Record (Fin n ⊕ Fin a)) : Finset (Point n) :=
  univ.filter fun x => ∃ y, meets R (Sum.elim (assignment x) y)

def records (n a w p : ℕ) : Finset (Record (Fin n ⊕ Fin a)) :=
  small (small univ w) p ×ˢ univ

def shortBook (n a w p : ℕ) : Dictionary n := (records n a w p).image result

def Splits (U : Finset (Point n)) (D : Dictionary n) (e : ℝ) :=
  ∃ B ⊆ D, (B.card:ℝ) ≤ e ∧ B.biUnion id = U

theorem projected_cover (F : CNF (Fin n ⊕ Y)) (hw : 0 < w) (hz : 1 ≤ z) :
    Splits (piece F) (shortBook n (usable F) w F.card)
      (potential z w F.card ((n+usable F)*2)) := by
  obtain ⟨G,hg,he⟩ := normalize F
  obtain ⟨B,hb,hB,h⟩ := short_cover G hw hz
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hb
  have hh : B ⊆ records n (usable F) w F.card := by
    intro R hr
    obtain ⟨h₁,h₂⟩ := hB R hr
    exact mem_product.mpr ⟨mem_small.mpr ⟨fun C hc =>
      mem_small.mpr ⟨subset_univ C,h₁ C hc⟩,h₂.trans hg⟩,mem_univ _⟩
  refine ⟨B.image result,image_mono _ hh,(Nat.cast_le.mpr card_image_le).trans
    (hb.trans (potential_mono hz hg le_rfl)),?_⟩
  ext x
  rw [piece,← he]
  simp only [mem_biUnion,mem_image,id_eq,mem_points,Proj,Set.mem_ofPred_eq,h,result]
  constructor
  · rintro ⟨_,⟨R,hr,rfl⟩,hh⟩
    obtain ⟨y,hy⟩ := (mem_filter.mp hh).2
    exact ⟨y,R,hr,hy⟩
  rintro ⟨y,R,hr,hy⟩
  exact ⟨_,⟨R,hr,rfl⟩,mem_filter.mpr ⟨mem_univ _,y,hy⟩⟩

theorem record_card (n a w p : ℕ) :
    (shortBook n a w p).card ≤ B (B ((n+a)*2) w) p * 2^((n+a)*2) := by
  refine card_image_le.trans ?_
  simp [records,card_small,Lit]

end
end Robust.Wide
