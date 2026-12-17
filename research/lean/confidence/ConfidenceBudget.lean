import ConfidenceSlope

/-!
# An uncapped cover budget with arbitrary positive rates
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

def Hits (G H : Graph V) :=
  (∀ E ∈ H, ∃ F ∈ G, F ⊆ E) ∧ ∀ F ∈ G, F.Nonempty

def Costly (H : Graph V) (w : V → ℝ) (T : ℝ) :=
  ∀ G, Hits G H → T ≤ Fragments.price w G

omit [DecidableEq V] in
theorem nn (hw : ∀ v, 0 < w v) (G : Graph V) :
    0 ≤ Fragments.price w G :=
  sum_nonneg fun _ _ => prod_nonneg fun v _ => (hw v).le

omit [DecidableEq V] in
theorem zero_cost (hw : ∀ v, 0 < w v) (H : Graph V) : Costly H w 0 :=
  fun G _ => nn hw G

omit [DecidableEq V] in
theorem to_hits (h : Covers G H) : Hits G H :=
  ⟨h.1, fun _ hF => (h.2 _ hF).1⟩

omit [DecidableEq V] in
theorem lower (hw : ∀ v, 0 < w v)
    (hp : ∀ G, Covers G H → T ≤ Fragments.price w G) : Costly H w T := by
  classical
  intro G hg
  let A := G.filter (fun F => ∃ E ∈ H, F ⊆ E)
  have hh : Covers A H := by
    constructor
    · intro E he
      obtain ⟨F,hf,hfe⟩ := hg.1 E he
      exact ⟨F,mem_filter.mpr ⟨hf,E,he,hfe⟩,hfe⟩
    intro F hf
    exact ⟨hg.2 _ (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
  exact (hp A hh).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => prod_nonneg fun v _ => (hw v).le))

omit [DecidableEq V] in
theorem optimum (hb : Based H W) (hw : ∀ v, 0 < w v) :
    ∃ G, Covers G H ∧ Costly H w (Fragments.price w G) := by
  have hh : Covers H H :=
    ⟨fun E he => ⟨E,he,Subset.rfl⟩,fun E he => ⟨(hb _ he).1,E,he,Subset.rfl⟩⟩
  have hm (G : Graph V) (hg : Covers G H) :
      G ∈ W.powerset.powerset.filter (fun A => Covers A H) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hg⟩
    intro F hf
    obtain ⟨E,he,hfe⟩ := (hg.2 _ hf).2
    exact mem_powerset.mpr (hfe.trans (hb E he).2)
  obtain ⟨G,hg,hmin⟩ := exists_min_image _ (Fragments.price w) ⟨H,hm H hh⟩
  exact ⟨G,(mem_filter.mp hg).2, lower hw fun A hA => hmin A (hm A hA)⟩

theorem union_bill (hw : ∀ v, 0 < w v) (G A : Graph V) :
    Fragments.price w (G ∪ A) ≤ Fragments.price w G + Fragments.price w A := by
  unfold Fragments.price
  rw [←sum_union_inter]
  exact le_add_of_nonneg_right (nn hw _)

end
end Flagship.Containers.Routing.Precision
