import MissedLabels

/-!
# A finite criterion for uncovering a sparse rectangle from probes
-/
namespace Robust
open Finset Typical
open scoped Classical
noncomputable section

structure Test where
  B : ℕ
  C : ℕ
  J : ℝ
  ρ : ℝ
  θ : ℝ
  η : ℝ
  β : ℝ
  χ : ℝ
  v : ℕ
  τ : ℝ
  π : ℝ

structure Valid (u : Test) (L R : Type) [Fintype L] [Fintype R] : Prop where
  caps : Caps L R u.B u.C u.J
  J : 0 < u.J
  ρ : 0 < u.ρ
  small : 4*u.ρ ≤ 1
  θ : 0 < u.θ
  χ : 0 < u.χ
  β : 0 ≤ u.β
  τ : 0 ≤ u.τ
  π : 0 < u.π
  right : u.θ*size R ≤ u.η
  left : u.θ*(u.ρ*u.B)*short (u.ρ*u.B) R + 2*u.χ*u.J ≤ u.θ*(u.ρ*u.B)*u.η
  records : 2*(volume (Fintype.card L) (short (u.ρ*u.B) R):ℝ)*u.β ≤ u.τ
  sample : 2*size (L × R)*Real.exp (-(u.v:ℝ)*u.χ) ≤ u.J

variable {X L R : Type} [Fintype L] [Fintype R]
  {u : Test} {H G G' : Matrix L R} {J ρ : ℝ} {S W : Finset X}

omit [Fintype L] [Fintype R] in
theorem remain_extend (G G' : Matrix L R) (U : Finset L) (V : Finset R) :
    (remain G' U V).card ≤ (remain G U V).card + (G' \ G).card := by
  have h : remain G' U V ⊆ remain G U V ∪ (G' \ G) := by
    intro e he
    simp only [mem_union,mem_remain,mem_sdiff] at *
    tauto
  exact (card_le_card h).trans (card_union_le _ _)

theorem Sparse.extend (h : Sparse G ρ J) (he : ((G' \ G).card:ℝ) ≤ J) :
    Sparse G' ρ (2*J) := by
  obtain ⟨U,V,hu,hv,hr⟩ := h
  refine ⟨U,V,hu,hv,?_⟩
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (remain_extend G G' U V)
  rw [Nat.cast_add] at hh
  linarith only [hh,hr,he]

def safe (f : X → Matrix L R) (H : Matrix L R) (S : Finset X) :=
  ∀ x ∈ S, Disjoint H (f x)

def strong (u : Test) (S W : Finset X) : Prop :=
  u.τ*S.card < ((W ∩ S).card:ℝ) ∧ u.π*W.card < ((W ∩ S).card:ℝ)

def signal (u : Test) (f : X → Matrix L R) (H : Matrix L R) (y : Fin u.v → X) :=
  H ⊆ unseen f y ∧ Sparse (unseen f y) u.ρ (2*u.J)

theorem safe.subset {f : X → Matrix L R} (h : safe f H S) {v : ℕ} {y : Fin v → X}
    (hy : y ∈ probes v S) : H ⊆ unseen f y := by
  intro e he
  apply mem_compl.mpr
  intro h'
  obtain ⟨i,hi⟩ := mem_observed.mp h'
  exact disjoint_left.mp (h _ (mem_probes.mp hy i)) he hi

theorem signal_count [Nonempty L] (A : X → Finset L) (Z : X → Finset R)
    (hu : Valid u L R) (hs : safe (incid A Z) H S)
    (hh : Spread A Z S u.ρ u.η u.β) (hw : strong u S W) :
    u.π^u.v * (W.card:ℝ)^u.v ≤
      2 * (((probes u.v W).filter (signal u (incid A Z) H)).card:ℝ) := by
  let T := W ∩ S
  have ht : T ⊆ S := inter_subset_right
  have hr := mul_le_mul_of_nonneg_right hu.records (Nat.cast_nonneg (α:=ℝ) S.card)
  rw [mul_assoc _ u.β] at hr
  have hg := sparse A Z hu.caps hu.J hu.ρ hu.small hh hu.β ht hu.θ hu.χ hu.right hu.left
    (hr.trans_lt hw.1)
  have hi : ((probes u.v T).filter fun y =>
      ((unseen (incid A Z) y \ rare (incid A Z) T u.χ).card:ℝ) ≤ u.J) ⊆
      (probes u.v W).filter (signal u (incid A Z) H) := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_probes.mpr (fun i => (mem_inter.mp (mem_probes.mp hy i)).1),
      hs.subset (mem_probes.mpr fun i => ht (mem_probes.mp hy i)),hg.extend he⟩
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg hu.π.le (by positivity)) hw.2.le _).trans
    ((missed (incid A Z) T hu.J hu.sample).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hi)) (by norm_num)))

end
end Robust
