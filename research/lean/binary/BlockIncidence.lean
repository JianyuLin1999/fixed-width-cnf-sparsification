import PrintedModel

/-!
# One-sided tail from the degree cap on each positive block
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


variable {B : ℝ} {Y : Alphabet h M} {V : CNF (m*h)}

theorem degree_cap (V : CNF (m*h)) (Y : Alphabet h M) (i : Fin m) (v : Fin h) :
    degree (V ∩ input m Y) (pos i v) ≤ h := by
  have hsub : hits (V ∩ input m Y) (pos i v) ⊆ univ.image (clause i v) := by
    intro c hc
    obtain ⟨hc,hl⟩ := hits_iff.mp hc
    obtain ⟨j,w,u,_,rfl⟩ := (mem_filter.mp (mem_inter.mp hc).2).2
    change pos i v ∈ ({pos j w,pos j u} : Clause (m*h)) at hl
    rcases mem_insert.mp hl with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective (Prod.mk.inj he).1)
      exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
    have hev := mem_singleton.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective (Prod.mk.inj hev).1)
    exact mem_image.mpr ⟨w,mem_univ _,by rw [clause,clause,pair_comm]⟩
  exact (card_le_card hsub).trans (card_image_le.trans_eq (by simp))

def high (G : CNF n) (R : ℝ) :=
  univ.filter (fun v : Fin n => R < (degree G (v,true):ℝ))

theorem high_mem : i ∈ high G R ↔ R < (degree G (i,true):ℝ) := by simp [high]

theorem high_more {G' : CNF n} (hs : G ⊆ G') (hr : x ≤ R) :
    high G R ⊆ high G' x := fun _ hi => high_mem.mpr
      (hr.trans_lt ((high_mem.mp hi).trans_le (Nat.cast_le.mpr (degree_mono hs _))))

def layer (Y : Alphabet h M) (V : CNF (m*h)) (α : ℝ) (i : Fin m) :=
  univ.filter (fun v : Fin h => finProdFinEquiv (i,v) ∈ high (V ∩ input m Y) ((1-α)*h))

end
end Flagship.Binary.Paper
