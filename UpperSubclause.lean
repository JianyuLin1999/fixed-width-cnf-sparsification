import UpperThreshold
import SparsificationLemma.Cal.Thr
import SparsifyWidthK.Refine
import SparsifyWidthK.ProgMain
import CountKSatRate.Leaf

/-! The penultimate estimate (5.4) for any nonempty subclause of size r.
Occurrence here counts distinct clauses of the complete output, on the
original variables, including the disjoint-branching side units. -/

namespace ExactWidth.Upper
open Finset Groundwork Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate
  SparsificationLemma SparsificationLemma.Cal

private theorem leaf_nf {θ : ℕ → ℕ} {k D : ℕ} (hr : Refines θ k) (φ : PFml)
    {x : CNode} (hx : x ∈ tree θ k D φ) : NF x.1 := by
  have h : x.1 ∈ leaves (stepK θ k) D (rootP φ) := by
    rw [← stUnchanged θ k D (rootP φ) []]
    exact List.mem_map_of_mem hx
  let inv (s : PFml) (_ _ : ℕ) := NF s
  have next : ∀ s p t l r, inv s p t → stepK θ k s = some (l,r) →
      inv l (p+1) t ∧ inv r (p+1) (t+1) := by
    intro s p t l r nf st
    cases hh : pickK θ k s with
    | none => simp [stepK,hh] at st
    | some hp =>
      obtain ⟨H,P⟩ := hp
      obtain ⟨_,_,_,nP,nH⟩:=hr.some s H P nf hh
      simp only [stepK,hh,Option.map_some,Option.some.injEq,Prod.mk.injEq] at st
      obtain ⟨rfl,rfl⟩:=st
      exact ⟨WidthK.ProgMain.nf_addP (WidthK.ProgMain.NF_singleton nH) nf,
             WidthK.ProgMain.nf_addP nP nf⟩
  obtain ⟨_,_,nf⟩:=exists_of_mem_leaves (q:=1) next D (rootP φ) 0 0 (hr.nf_root φ) _ h
  exact nf

/-- Calabro trees stop with no active heart in the main clauses of a leaf. -/
private theorem no_heart {α k n : ℕ} {ψ : PFml} (ha : 1 ≤ α) (hk : 1 ≤ k)
    (ok : IsKCNF k n ψ) {x : CNode} (hx : x ∈ tree (thetaC α) k (depthC α k n) ψ) :
    Leaf (thetaC α) k (toFin x.1) := by
  have hr := WidthK.Refine.stRefines (thetaC α) k (stThrCal α k ha).pos
  refine hr.none _ (leaf_nf hr ψ hx) ?_
  have h:=(gen ha hk ok).1 x hx
  cases e : pickK (thetaC α) k x.1 with
  | none => rfl
  | some hp => simp [stepC,e] at h

/-- The count for a subclause in all output clauses, after dropping repeated
literal/clause representations by the usual set convention. -/
def frequency (G : PFml) (H : Finset PLit) : ℕ :=
  ((toFin G).filter fun C => H ⊆ C).card

private theorem layers {α k : ℕ} {x : CNode}
    (lf : Leaf (thetaC α) k (toFin x.1))
    (width : ∀ C ∈ toFin (out x), C.card ≤ k)
    (H : Finset PLit) (hn : H.Nonempty) (hk : H.card ≤ k) :
    frequency (out x) H ≤ ∑ d ∈ range (k-H.card+1), thetaC α d := by
  classical
  let F := toFin (out x)
  let E (d : ℕ) := Groundwork.Sparsify.over F (H.card+d) H
  have sub : (F.filter fun C => H ⊆ C) ⊆ (range (k-H.card+1)).biUnion E := by
    intro C hc
    obtain ⟨hf,hs⟩:=mem_filter.mp hc
    have hkc:=width _ hf
    have hr:=card_le_card hs
    refine mem_biUnion.mpr ⟨C.card-H.card,mem_range.mpr (by omega), ?_⟩
    exact mem_filter.mpr ⟨hf,by omega,hs⟩
  have layer (d : ℕ) (hd : d∈range (k-H.card+1)) : (E d).card ≤ thetaC α d := by
    have jd : H.card+d≤k := by have := mem_range.mp hd; omega
    rcases d with _|d
    · have eq : ∀ C ∈ E 0, C=H := by
        intro C hc
        obtain ⟨_,hc,hs⟩ := mem_filter.mp hc
        exact (eq_of_subset_of_card_le hs (by simpa using hc.le)).symm
      have := card_le_one.mpr (fun C hc D hd => (eq C hc).trans (eq D hd).symm)
      exact (show (E 0).card ≤ 1 from this).trans (by simp [thetaC])
    · have mono : E (d+1) ⊆ Groundwork.Sparsify.over (toFin x.1) (H.card+(d+1)) H := by
        intro C hc
        obtain ⟨hf,j,sub⟩:=mem_filter.mp hc
        obtain ⟨cl,hcl,rfl⟩:=WidthK.ProgMain.mem_toFin.mp hf
        have hc' := List.mem_dedup.mp hcl
        apply mem_filter.mpr
        refine ⟨?_,j,sub⟩
        rcases List.mem_append.mp hc' with hs|hs
        · have un : cl.length=1 := by
            simpa only [beq_iff_eq] using (List.mem_filter.mp (List.mem_dedup.mp hs)).2
          have two := List.toFinset_card_le cl
          have pos := card_pos.mpr hn
          omega
        · exact WidthK.ProgMain.mem_toFin.mpr ⟨cl, hs, rfl⟩
      have lt : (Groundwork.Sparsify.over (toFin x.1) (H.card+(d+1)) H).card <
                 thetaC α (d+1) := by
        by_contra! hc
        exact lf _ jd H ⟨hn, by omega, by simpa using hc⟩
      exact (card_le_card mono).trans lt.le
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum layer))

/-- Simultaneous refined estimate at every nonempty subclause, up to the
width of the input, among the actual signed side-unit-completed outputs.
For size r the power is k−r before any relaxation. -/
theorem subclause_bound (k n α : ℕ) (φ : PFml) (hk : 2 ≤ k) (ha : 1 ≤ α)
    (hf : IsKCNF k n φ) :
    ∀ G∈outputs (thetaC α) k (depthC α k n) (noTaut φ), ∀ H : Finset PLit,
    H.Nonempty → H.card≤k → 8*frequency G H ≤ 16+(32*α)^(k-H.card) := by
  intro G hm H hn hw
  have ok := (stNoTaut φ).2.1 k n hf
  have hk1 : 1≤k := by omega
  have gok := ((gen ha hk1 ok).2.2.1 G hm).1
  obtain ⟨x,hx,rfl⟩:= List.mem_map.mp hm
  have width : ∀ C ∈ toFin (out x), C.card≤k := by
    intro C hC
    obtain ⟨cl,hm,rfl⟩:=WidthK.ProgMain.mem_toFin.mp hC
    exact (List.toFinset_card_le _).trans (gok cl hm).2.1
  have hl := layers (no_heart ha hk1 ok hx) width H hn hw
  by_cases he : H.card = k
  · simp [he,thetaC] at hl ⊢
    omega
  · have hv : 2≤k-H.card+1 := by omega
    obtain ⟨_,bd,id⟩:=stDegSum α (k-H.card+1) ha hv
    rw [Nat.add_sub_cancel] at id
    omega

/-- All guarantees refer to the same list of outputs. The local threshold
bounds apply simultaneously to every subclause of every piece. -/
theorem refined_tree (k n α : ℕ) (φ : PFml) (hk : 2 ≤ k) (ha : 1 ≤ α)
    (hf : IsKCNF k n φ) :
    ∃ fs : List PFml, (∀ G∈fs, IsKCNF k n G ∧ G.Nodup) ∧
      (fs.length : ℝ) ≤ (2 : ℝ) ^ (yC k α * n) ∧
      (∀ b, ExactlyOne b φ fs) ∧
      (∀ G∈fs, ∀ v, occN G v ≤ cap k α) ∧
      ∀ G∈fs, ∀ H : Finset PLit, H.Nonempty → H.card≤k →
        8*frequency G H ≤ 16+(32*α)^(k-H.card) := by
  let θ := thetaC α
  let D := depthC α k n
  obtain ⟨sat, well, _⟩ := stNoTaut φ
  have ok := well k n hf
  have atLeaf := (gen ha (by omega : 1 ≤ k) ok).2.2.1
  refine ⟨outputs θ k D (noTaut φ),fun G hG => ⟨(atLeaf G hG).1,
    stNodup θ k D _ G hG⟩,?_,?_,?_,subclause_bound k n α φ hk ha hf⟩
  · simpa only [outputs,List.length_map,θ,D] using factIIIy α k n _ ha hk ok
  · intro b
    obtain ⟨on,off⟩ := stExactlyOne θ k D (noTaut φ) b
    exact ⟨fun h => on ((sat b).2 h), fun h => off (fun g => h ((sat b).1 g))⟩
  · intro G hG v
    have c := (atLeaf G hG).2 v
    have b := (stDegSum α k ha hk).2.1
    unfold cap
    omega

end ExactWidth.Upper
