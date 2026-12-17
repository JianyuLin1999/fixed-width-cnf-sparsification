import RobustAdd
import CloneTransfer

/-!
# Relabeling a graph in a single copy
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {m : ℕ} {D Z : Finset (V × Fin m)} {J : Graph (V × Fin m)}

def line (i : Fin m) (W : Finset V) := copy W (fun _ => i)

def sheet (i : Fin m) (H : Graph V) := H.image (line i)

variable {i : Fin m}

theorem line_inj (i : Fin m) : Injective (line i : Finset V → Finset (V × Fin m)) :=
  image_injective (fun _ _ h => congrArg Prod.fst h)

theorem line_le (i : Fin m) : line i E ⊆ line i F ↔ E ⊆ F :=
  image_subset_image_iff (fun _ _ h => congrArg Prod.fst h)

theorem sheet_rank (hr : ranked H W r) (i : Fin m) :
    ranked (sheet i H) (line i W) r := by
  intro D hd
  obtain ⟨E,he,rfl⟩ := mem_image.mp hd
  obtain ⟨hn,hs,hu⟩ := hr E he
  exact ⟨hn.image _,(line_le i).mpr hs, by simpa only [line,count_copy] using hu⟩

theorem sheet_ok (H : Graph V) (i : Fin m) (X : Finset V) :
    Legal (sheet i H) (line i X) ↔ Legal H X := by
  constructor
  · exact fun hi E he hs => hi _ (mem_image_of_mem _ he) ((line_le i).mpr hs)
  · intro h D hd hs
    obtain ⟨E,he,rfl⟩ := mem_image.mp hd
    exact h E he ((line_le i).mp hs)

theorem sheet_loss (i : Fin m) (t : ℝ) (H : Graph V) (W : Finset V) :
    loss t (sheet i H) (line i W) = loss t H W := by
  have hh : (line i W).powerset = W.powerset.image (line i) := powerset_image
  have he : (line i W).card = W.card := count_copy _ _
  unfold loss downMass
  rw [hh,he,sum_image (line_inj i).injOn]
  have h : ∀ X, (line i X).card = (X : Finset V).card := fun _ => count_copy _ _
  simp only [downWeight,sheet_ok,h]

theorem sheet_heavy (i : Fin m) (hq : 0 ≤ q) (h : Heavy q x H) :
    Heavy q x (sheet i H) := by
  intro J hj
  have h₁ : Covers (J.image downstairs) H := by
    constructor
    · intro E he
      obtain ⟨D,hd,hs⟩ := hj.1 _ (mem_image_of_mem (line i) he)
      refine ⟨downstairs D,mem_image_of_mem _ hd,?_⟩
      simpa only [line,downstairs_copy] using
        (show downstairs D ⊆ downstairs (line i E) from image_subset_image hs)
    · intro F hf
      obtain ⟨D,hd,rfl⟩ := mem_image.mp hf
      obtain ⟨hne,Z,hz,hs⟩ := hj.2 D hd
      obtain ⟨E,he,rfl⟩ := mem_image.mp hz
      refine ⟨hne.image _,E,he,?_⟩
      simpa only [line,downstairs_copy] using
        (show downstairs D ⊆ downstairs (line i E) from image_subset_image hs)
  refine (h _ h₁).trans ?_
  rw [bill_sum,bill_sum]
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans_eq ?_
  apply sum_congr rfl
  intro D hd
  obtain ⟨_,Z,hz,hs⟩ := hj.2 D hd
  obtain ⟨E,he,rfl⟩ := mem_image.mp hz
  have hD : (downstairs D).card = D.card :=
    (count_copy _ _).symm.trans (congrArg Finset.card (from_copy hs))
  rw [hD]

end
end Flagship.Containers.Routing
