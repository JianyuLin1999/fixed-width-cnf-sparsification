import ReuseSquareFree

/-!
# The matching lower bound for the price
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

abbrev Word (d : ℕ) := Axis d → ZMod 3
abbrev Ground (d k m : ℕ) := Site (Node d) k m
def test (d k m : ℕ) := family (arcs (target (d:=d))) k m

theorem extent (d k m : ℕ) :
    Fintype.card (Ground d k m) = 2*Fintype.card (Word d)*k*m := by
  rw [Fintype.card_prod,Fintype.card_prod (Node d),Fintype.card_fin,Fintype.card_fin,
    show Fintype.card (Node d) = 2*Fintype.card (Word d) by
      rw [Fintype.card_prod,Fintype.card_bool]]

def left (x : Word d) : Node d := (false,x)

def street (k : ℕ) (i : Fin d) (x : Word d) :=
  sheet k ({left x,target (left x) i} : Finset (Node d))

theorem unique {x y : Word d} (k : ℕ) (i : Fin d) {w : Node d × Fin k}
    (h : w ∈ street k i x) (h' : w ∈ street k i y) : x = y := by
  have hx := (mem_product.mp h).1
  have hy := (mem_product.mp h').1
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with ha|ha <;> rcases hy with hb|hb
  · exact congrArg Prod.snd (ha.symm.trans hb)
  · have he : false = true := congrArg Prod.fst (ha.symm.trans hb)
    contradiction
  · have he : true = false := congrArg Prod.fst (ha.symm.trans hb)
    contradiction
  · exact congrArg Prod.snd (target_inj i (ha.symm.trans hb))

theorem floor_one (hd : 0 < d) (k : ℕ)
    {G : Graph (Node d × Fin k)} (hg : Covers G (base (arcs target) k)) :
    (Fintype.card (Word d):ℝ) ≤ bill 1 G := by
  let i : Fin d := ⟨0,hd⟩
  have h₁ : ∀ x : Word d, ∃ F ∈ G, F ⊆ street k i x :=
    fun x => hg.1 _ (mem_image_of_mem (sheet k) (arc_in target (left x) i))
  choose f hF h using h₁
  have hi : Injective f := by
    intro x y he
    obtain ⟨w,hw⟩ := (hg.2 _ (hF x)).1
    exact unique k i (h x hw) (h y (he ▸ hw))
  have hr := card_le_card (show univ.image f ⊆ G from image_subset_iff.mpr (fun x _ => hF x))
  rw [card_image_of_injective _ hi,card_univ] at hr
  simpa [bill_sum] using (show (Fintype.card (Word d):ℝ) ≤ (G.card:ℝ) by exact_mod_cast hr)

theorem floor (hd : 0 < d) (k : ℕ) (hm : 0 < m) :
    Heavy (1/(m:ℝ)) (Fintype.card (Word d)) (test d k m) := by
  intro G hg
  obtain ⟨J,hj,hw⟩ := project_price hm (show (0:ℝ) ≤ 1 by norm_num) hg
  exact (floor_one hd k hj).trans hw

end
end Flagship.Containers.Routing.Reused.Hierarchy
