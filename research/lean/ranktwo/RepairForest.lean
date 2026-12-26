import RepairPlan

/-!
# A partition into isolated sites and balanced bipartite targets
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

inductive Forest (H : Graph V) (w : V → ℝ) : Finset V → ℝ → Prop
  | clear (A : Finset V) (hf : Free H A) : Forest H w A (links H w A A)
  | block (A B : Finset V) (hd : Disjoint A B) (hf : Free H (A ∪ B)) :
      Forest H w (A ∪ B) (offer H w A B)
  | join {A B : Finset V} {a b : ℝ} (hd : Disjoint A B)
      (p : Forest H w A a) (q : Forest H w B b) :
      Forest H w (A ∪ B) (a+b+2*links H w A B)

theorem Forest.plan (p : Forest H w U e) : Layout H w U e := by
  induction p with
  | clear A hf => exact .clear A hf
  | block A B hd hf => exact .block A B hd hf
  | join hd _ _ ia ib => exact .join hd ia ib

theorem Forest.bound (p : Forest H w U e) (hw : ∀ i, 0 < w i) (hs : U ⊆ W) :
    rho H w W ≤ vol w (W \ U)+e := by
  have hh := (Layout.erase (W \ U) disjoint_sdiff_self_left p.plan).bound hw
  rwa [sdiff_union_of_subset hs] at hh

theorem Layout.normalize (p : Layout H w W e) (hw : ∀ i, 0 < w i) :
    ∃ U ⊆ W, ∃ c, Forest H w U c ∧ vol w W - vol w U + c ≤ e := by
  induction p with
  | clear A hf => exact ⟨A,Subset.rfl,_,.clear A hf,by simp⟩
  | block A B hd hf => exact ⟨_,Subset.rfl,_,.block _ _ hd hf,by simp⟩
  | @join A B a b hd _ _ ia ib =>
    obtain ⟨X,hx,c,pc,hc⟩ := ia
    obtain ⟨Y,hy,d,pd,he⟩ := ib
    refine ⟨X ∪ Y,union_subset_union hx hy,_,.join (hd.mono hx hy) pc pd,?_⟩
    rw [vol_add hd,vol_add (hd.mono hx hy)]
    linarith only [hc,he,links_mono hw H hx hy]
  | @erase A B b hd _ ib =>
    obtain ⟨Y,hy,d,pd,he⟩ := ib
    refine ⟨Y,Subset.trans hy subset_union_right,d,pd,?_⟩
    rw [vol_add hd]
    linarith only [he]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
