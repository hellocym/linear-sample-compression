import SampleCompressionBooleanComposition

/-! A structural route with improper decoders: minimum positive generators
of intersection-closed classes are shattered, hence compress linearly.
The analogous ambient superclasses can be mixed without an index. -/
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
universe u
variable {X : Type u}

def MeetClosed (H : Set (X → Bool)) : Prop :=
  ∀ g∈H,∀ f∈H,(fun x => g x && f x)∈H

def ContainsAll (g : X → Bool) (P : Finset X) : Prop :=
  ∀ x∈P,g x=true

def Generates (H : Set (X → Bool)) (K P : Finset X) : Prop :=
  K⊆P ∧ ∀ g∈H,ContainsAll g K → ContainsAll g P

/-- A minimal positive generator has a witness for the indispensability of
each of its points. Closure under conjunction combines those witnesses. -/
theorem generated_by_shattered {H : Set (X → Bool)} (hH : MeetClosed H)
    {P : Finset X} (hP : ∃ g∈H, ContainsAll g P) :
    ∃ K : Finset X, Generates H K P ∧ Shatters H K := by
  classical
  let F := P.powerset.filter (fun K => Generates H K P)
  have hF : F.Nonempty := ⟨P,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,Finset.Subset.rfl,fun _ _ hg => hg⟩⟩
  obtain ⟨K,hKF,hmin⟩ := Finset.exists_min_image F Finset.card hF
  have hgen := (Finset.mem_filter.mp hKF).2
  refine ⟨K,hgen,?_⟩
  obtain ⟨target,ht,htP⟩ := hP
  have htK : ContainsAll target K := fun x hx => htP x (hgen.1 hx)
  have witness (x : X) (hx : x∈K) :
      ∃ g∈H,ContainsAll g (K.erase x) ∧ g x=false := by
    by_contra hn
    push Not at hn
    have hall (g : X → Bool) (hg : g∈H) (hfit : ContainsAll g (K.erase x)) : g x=true := by
      have hh := hn g hg hfit
      cases he : g x <;> simp_all
    have hsub : K.erase x⊆P := (Finset.erase_subset _ _).trans hgen.1
    have hsmall : Generates H (K.erase x) P := by
      refine ⟨hsub,?_⟩
      intro g hg hfit
      apply hgen.2 g hg
      intro y hy
      by_cases he : y=x
      · subst y
        exact hall g hg hfit
      · exact hfit y (Finset.mem_erase.mpr ⟨he,hy⟩)
    have hmem : K.erase x∈F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hsmall⟩
    have hc := hmin (K.erase x) hmem
    rw [Finset.card_erase_of_mem hx] at hc
    have hpos := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  have combine (N : Finset X) (hNK : N⊆K) :
      ∃ g∈H,(∀ x∈K,x∉N → g x=true) ∧ ∀ x∈N,g x=false := by
    induction N using Finset.induction_on with
    | empty =>
      exact ⟨target,ht,fun x hx _ => htK x hx,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨hAK,hsK⟩ := Finset.insert_subset_iff.mp hNK
      obtain ⟨g,hg,hgtrue,hgfalse⟩ := ih hsK
      obtain ⟨f,hf,hftrue,hffalse⟩ := witness a hAK
      refine ⟨fun x => g x && f x,hH g hg f hf,?_,?_⟩
      · intro x hx hnot
        have hxa : x≠a := fun he => hnot (he ▸ Finset.mem_insert_self _ _)
        have hns : x∉s := fun hs => hnot (Finset.mem_insert_of_mem hs)
        simp [hgtrue x hx hns,hftrue x (Finset.mem_erase.mpr ⟨hxa,hx⟩)]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hffalse]
        · simp [hgfalse x hx]
  intro b
  let N := K.filter (fun x => b x=false)
  obtain ⟨g,hg,hgt,hgf⟩ := combine N (Finset.filter_subset _ _)
  refine ⟨g,hg,?_⟩
  intro x hx
  cases he : b x
  · exact hgf x (Finset.mem_filter.mpr ⟨hx,he⟩)
  · exact hgt x hx (fun h => Bool.false_ne_true ((Finset.mem_filter.mp h).2.symm.trans he))

noncomputable def meetDecoder (H : Set (X → Bool)) (U : Sample X) (x : X) : Bool :=
  by classical exact decide (∀ g∈H,(∀ p∈U,g p.1=true) → g x=true)

theorem meetClosed_compressible {H : Set (X → Bool)} {d : ℕ}
    (hH : MeetClosed H) (hd : VCAtMost H d) : Compressible H d := by
  classical
  have pick : ∀ S,Realizable H S → ∃ U : Sample X,U⊆S ∧ U.card≤d ∧ Fits (meetDecoder H U) S := by
    intro S hs
    obtain ⟨target,ht,hfit⟩ := hs
    let P := (S.filter (fun p => p.2=true)).image Prod.fst
    have htP : ContainsAll target P := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hpS,hpb⟩ := Finset.mem_filter.mp hp
      exact (hfit p.1 p.2 hpS).trans hpb
    obtain ⟨K,hgen,hsh⟩ := generated_by_shattered hH ⟨target,ht,htP⟩
    let U := K.image (fun x => (x,true))
    have hUS : U⊆S := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (hgen.1 hx)
      obtain ⟨hzS,hzb⟩ := Finset.mem_filter.mp hz
      have he' : z=(x,true) := Prod.ext he hzb
      rw [← he']
      exact hzS
    have hUc : U.card≤d := Finset.card_image_le.trans (hd K hsh)
    refine ⟨U,hUS,hUc,?_⟩
    intro x b hp
    cases b
    · unfold meetDecoder
      apply decide_eq_false
      intro h
      have htU : ∀ p∈U,target p.1=true := by
        intro p hpU
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hpU
        exact htP z (hgen.1 hz)
      exact Bool.false_ne_true ((hfit x false hp).symm.trans (h target ht htU))
    · unfold meetDecoder
      apply decide_eq_true
      intro g hg hgu
      have hgK : ContainsAll g K := fun z hz => hgu (z,true) (Finset.mem_image.mpr ⟨z,hz,rfl⟩)
      have hxP : x∈P := Finset.mem_image.mpr ⟨(x,true),Finset.mem_filter.mpr ⟨hp,rfl⟩,rfl⟩
      exact hgen.2 g hg hgK x hxP
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else ∅,meetDecoder H,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

def SignedMeet (b g f : X → Bool) : X → Bool :=
  fun x => if b x then g x || f x else g x && f x

def SignedMeetClosed (H : Set (X → Bool)) (b : X → Bool) : Prop :=
  ∀ g∈H,∀ f∈H,SignedMeet b g f∈H

def flipLabels (b g : X → Bool) : X → Bool := fun x => xor (b x) (g x)

noncomputable def flipSample (b : X → Bool) (S : Sample X) : Sample X :=
  by classical exact S.image (fun p => (p.1,xor (b p.1) p.2))

def flipClass (b : X → Bool) (H : Set (X → Bool)) : Set (X → Bool) :=
  Set.range (fun g : ↑H => flipLabels b g.val)

theorem flipLabels_involutive (b g : X → Bool) : flipLabels b (flipLabels b g)=g := by
  funext x
  unfold flipLabels
  cases b x <;> cases g x <;> rfl

theorem flipSample_involutive (b : X → Bool) (S : Sample X) : flipSample b (flipSample b S)=S := by
  classical
  unfold flipSample
  rw [Finset.image_image]
  have he : (fun p : X×Bool => (p.1,xor (b p.1) (xor (b p.1) p.2)))=id := by
    funext p
    rcases p with ⟨x,y⟩
    cases b x <;> cases y <;> rfl
  change Finset.image (fun p : X×Bool => (p.1,xor (b p.1) (xor (b p.1) p.2))) S=S
  rw [he,Finset.image_id]

theorem flipClass_vc {H : Set (X → Bool)} {d : ℕ} (b : X → Bool)
    (hd : VCAtMost H d) : VCAtMost (flipClass b H) d := by
  intro A hA
  apply hd A
  intro g
  obtain ⟨f,⟨a,rfl⟩,hfit⟩ := hA (flipLabels b g)
  refine ⟨a.val,a.property,?_⟩
  intro x hx
  have he : flipLabels b (flipLabels b a.val) x = flipLabels b (flipLabels b g) x :=
    congrArg (xor (b x)) (hfit x hx)
  simpa only [flipLabels_involutive] using he

theorem flip_meetClosed {H : Set (X → Bool)} {b : X → Bool}
    (hc : SignedMeetClosed H b) : MeetClosed (flipClass b H) := by
  rintro _ ⟨g,rfl⟩ _ ⟨f,rfl⟩
  refine ⟨⟨SignedMeet b g.val f.val,hc _ g.property _ f.property⟩,?_⟩
  funext x
  change xor (b x) (SignedMeet b g.val f.val x) = (xor (b x) (g.val x) && xor (b x) (f.val x))
  unfold SignedMeet
  cases hb : b x <;> cases hg : g.val x <;> cases hf : f.val x <;> simp_all

theorem compressible_of_flipped {H : Set (X → Bool)} {r : ℕ} (b : X → Bool)
    (hc : Compressible (flipClass b H) r) : Compressible H r := by
  classical
  obtain ⟨enc,dec,hok⟩ := hc
  refine ⟨fun S => flipSample b (enc (flipSample b S)),
    fun U => flipLabels b (dec (flipSample b U)),?_⟩
  intro S hs
  obtain ⟨g,hg,hfit⟩ := hs
  have hreal : Realizable (flipClass b H) (flipSample b S) := by
    refine ⟨flipLabels b g,⟨⟨g,hg⟩,rfl⟩,?_⟩
    intro x y hp
    obtain ⟨p,hpS,he⟩ := Finset.mem_image.mp hp
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    change xor (b x) (g x)=y
    rw [← hx,hfit p.1 p.2 hpS,hy]
  obtain ⟨hsub,hcard,hf⟩ := hok (flipSample b S) hreal
  have hsub' : flipSample b (enc (flipSample b S))⊆S := by
    have he : flipSample b (enc (flipSample b S))⊆flipSample b (flipSample b S) :=
      Finset.image_mono _ hsub
    rwa [flipSample_involutive] at he
  have hcard' : (flipSample b (enc (flipSample b S))).card≤r :=
    Finset.card_image_le.trans hcard
  refine ⟨hsub',hcard',?_⟩
  intro x y hxy
  change flipLabels b (dec (flipSample b (flipSample b (enc (flipSample b S))))) x=y
  rw [flipSample_involutive]
  have hm : (x,xor (b x) y)∈flipSample b S := Finset.mem_image.mpr ⟨(x,y),hxy,rfl⟩
  have he := hf x _ hm
  unfold flipLabels
  rw [he]
  cases b x <;> cases y <;> rfl

theorem signedMeetClosed_compressible {H : Set (X → Bool)} {d : ℕ} (b : X → Bool)
    (hH : SignedMeetClosed H b) (hd : VCAtMost H d) : Compressible H d :=
  compressible_of_flipped b (meetClosed_compressible (flip_meetClosed hH) (flipClass_vc b hd))

/-- Allowing ambient superclasses rather than exact subclasses is essential:
the decoder may be improper, and realizability is monotone. -/
theorem priorSeedPool_mono_class {H G : Set (X → Bool)} {r B : ℕ}
    (hHG : H⊆G) (h : PriorSeedPool G r B) : PriorSeedPool H r B := by
  obtain ⟨pool,p,hpool⟩ := h
  refine ⟨pool,p,?_⟩
  intro S hs
  obtain ⟨g,hg,hfit⟩ := hs
  exact hpool S ⟨g,hHG hg,hfit⟩

theorem priorSeedPool_of_compressible {H : Set (X → Bool)} {r : ℕ}
    (h : Compressible H r) : PriorSeedPool H r 0 := by
  classical
  obtain ⟨enc,dec,hok⟩ := h
  refine ⟨fun U => {dec U},fun _ _ => 1,?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok S hs
  refine ⟨enc S,hsub,hcard,?_,by simp,fun _ => 1,?_,by simp,?_,?_,?_⟩
  · intro g hg; norm_num
  · intro g hg; norm_num
  · intro g hg hh; norm_num
  · intro z hz
    have he : ({dec (enc S)} : Finset (X → Bool)).filter (fun g => g z.1=z.2) = {dec (enc S)} := by
      apply Finset.filter_eq_self.mpr
      intro g hg
      rw [Finset.mem_singleton.mp hg]
      exact hfit z.1 z.2 hz
    rw [he]
    norm_num
  · simp

/-- Covering by ambient signed-meet-closed classes of bounded VC dimension
is sufficient, even if the original class is not itself closed. -/
theorem prior_of_ambient_signedMeet_cover {H : Set (X → Bool)}
    {m r L : ℕ} (hm : 0<m) (hL : m≤2^L) (G : Fin m → Set (X → Bool))
    (b : Fin m → X → Bool) (hcover : H⊆⋃ i,G i)
    (hclosed : ∀ i,SignedMeetClosed (G i) (b i)) (hvc : ∀ i,VCAtMost (G i) r) :
    PriorSeedPool H r L := by
  have h := prior_seed_pool_iUnion (B:=0) hm hL G
    (fun i => priorSeedPool_of_compressible (signedMeetClosed_compressible (b i) (hclosed i) (hvc i)))
  exact priorSeedPool_mono_class hcover (by simpa using h)

#print axioms meetClosed_compressible
#print axioms signedMeetClosed_compressible
#print axioms prior_of_ambient_signedMeet_cover
end SampleCompression.SeedResearch
