import Neighbours

/-!
# Bounded obstructions to simultaneous sampling

If rows indexed by disjoint small sets have the right pairwise
intersections, all badly sampling rows meet a bounded set of vertices.
The witness test F is unrestricted and can be chosen after the rows.
-/
namespace Typical.Links
open Finset Incidences Extensions Signal Trials Blocks
open scoped Classical
noncomputable section
variable {n i : ℕ} {C : Finset (Point n)}

def Separate (C : Finset (Point n)) :=
  ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → Disjoint X Y

theorem transversal (hi : 0 < i) (s : ℕ) (bad : Point n → Prop)
    (h : ∀ C ⊆ sets n i, Separate C → (∀ X ∈ C, bad X) → C.card ≤ s) :
    ∃ B : Point n, B.card ≤ s*i ∧
      ∀ X ∈ sets n i, Disjoint X B → ¬bad X := by
  let A := (sets n i).powerset.filter (fun C => Separate C ∧ ∀ X ∈ C, bad X)
  have hA : A.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Separate]⟩⟩
  obtain ⟨C,hC,hm⟩ := exists_max_image A card hA
  obtain ⟨hc,hs,hb⟩ := mem_filter.mp hC
  have hh := mem_powerset.mp hc
  refine ⟨C.biUnion id,?_,?_⟩
  · apply card_biUnion_le.trans
    have hu (X) (hx : X ∈ C) : (id X).card ≤ i := (mem_sets.mp (hh hx)).le
    apply (sum_le_sum hu).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h _ hh hs hb)
  intro X hx hd hbad
  have hd' (Y) (hy : Y ∈ C) : Disjoint X Y :=
    hd.mono_right (fun _ hm => mem_biUnion.mpr ⟨Y,hy,hm⟩)
  have hn : X ∉ C := by
    intro hh
    have he : X = ∅ := disjoint_self.mp (hd' X hh)
    rw [he] at hx
    have h0 := mem_sets.mp hx
    simp only [card_empty] at h0
    omega
  have hA' : insert X C ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hh),?_,?_⟩
    · intro Y hy Z hz hne
      rcases mem_insert.mp hy with ey|hy'
      · subst Y
        exact hd' Z ((mem_insert.mp hz).resolve_left (Ne.symm hne))
      rcases mem_insert.mp hz with ez|hz'
      · subst Z
        exact (hd' Y hy').symm
      exact hs _ hy' _ hz' hne
    intro Y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hbad
    exact hb _ hy
  have hmax := hm _ hA'
  rw [card_insert_of_notMem hn] at hmax
  omega

variable {V : Type*} [DecidableEq V] {q M a e : ℝ} {T : Finset V} {R : Point n → Finset V}

def RowsOn (i : ℕ) (T : Finset V) (R : Point n → Finset V) (q M e : ℝ) : Prop :=
  ∀ C ⊆ sets n i, Separate C → Incidences.System T C R q M e

def exceptions (i : ℕ) (q a : ℝ) := ⌈8/(a^2*q)⌉₊*i

theorem RowsOn.upper (hr : RowsOn i T R q M e) (hi : 0 < i)
    (he : 0 ≤ e) (he' : e ≤ 1) (hq : 0 < q) (hm : 0 < M)
    (ha : 0 < a) (hs : 16*e ≤ a^2)
    {F : Finset V} (hf : F ⊆ T) :
    ∃ B : Point n, B.card ≤ exceptions i q a ∧ ∀ X ∈ sets n i, Disjoint X B →
      ((F ∩ R X).card:ℝ) ≤ q*((F.card:ℝ)+a*M) := by
  let bad := fun X => q*((F.card:ℝ)+a*M) < ((F ∩ R X).card:ℝ)
  have h (C : Finset (Point n)) (hc : C ⊆ sets n i) (hd : Separate C)
      (hb : ∀ X ∈ C, bad X) : C.card ≤ ⌈8/(a^2*q)⌉₊ := by
    have hu (X) (hx : X ∈ C) : a*q*M+q*F.card ≤ ((F ∩ R X).card:ℝ) := by
      have hh := hb X hx
      unfold bad at hh
      linarith
    have ht := (hr C hc hd).large_deviation he he' hq.le hm ha hs hf hu
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil _)
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨B,hB,h'⟩ := transversal hi _ bad h
  exact ⟨B,hB,fun X hx hd => le_of_not_gt (h' X hx hd)⟩

end
end Typical.Links
