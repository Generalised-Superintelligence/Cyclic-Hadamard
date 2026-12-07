import CyclicHadamard.V3439Mod

/-!
# Certificates for v = 3439 in the ring of integers of `M`

All the facts below are identities or congruences between explicit elements of `OM`, checked by
the kernel. `om_contra` combines them: an element `α` with `α ᾱ = 215⁴⁵` whose images under the
eight maps `φ_r : OM → ℤ/5⁴⁵` and `ψ_r : OM → ℤ/43⁴⁵` are divisible by `5^(15 a_r)` and
`43^(9 b_r)`, with `a_r + a_(r+2) ≥ 3` and `b_r + b_(r+2) ≥ 5`, does not exist.

* `φ_r` and `ψ_r` (`r < 4`) are the reductions of `OM` at the four primes above 5 and the four
  primes above 43; all eight primes split completely in `M`. `φ_(r+2)` is `φ_r` after complex
  conjugation, and similarly for `ψ`.
* `pi s₀ s₁` (`s₀, s₁ ≤ 3`) satisfies `π π̄ = 5⁴⁵`, and `π̄` is divisible by `5^(45 - 15 s_r)`
  at `φ_r`, where `s = (s₀, s₁, 3 - s₀, 3 - s₁)`. It generates `Π 𝔭_r^(15 s_r)`; the primes above
  5 have classes of order 5 in the class group `ℤ/25`, so these ideals are principal.
* `nu t₀ t₁` (`t₀, t₁ ≤ 5`) satisfies `ν ν̄ = 43⁴⁵ γ`, with `γ` one of eight totally positive
  elements `gam i` of norm 5, 43 or 215, and `ν̄` is divisible by `43^(45 - 9 t_r)` at `ψ_r`,
  `t = (t₀, t₁, 5 - t₀, 5 - t₁)`. The ideal `Π 𝔮_r^(9 t_r)` is never principal; `ν` generates
  its product with an ideal `𝔟̄` of norm 5, 43 or 215 in the inverse class, and `γ` generates
  `𝔟 𝔟̄`.
* `noSol i`: no element `x` of `OM` has `x x̄ = gam i`. With `γ'` the Galois conjugate of
  `γ = gam i` in `ℚ(√181)`, `x x̄ = γ` forces `Tr(γ' x x̄) = 4 N(γ)`; a sum-of-squares identity for
  this positive definite form bounds `x` to a box of at most 63 points, and none of them works.
-/

namespace CyclicHadamard

namespace V3439

open OM Emb

set_option maxRecDepth 20000

/-! ### The reductions at the primes above 5 and 43 -/

def q5 : Int := 5 ^ 45
def q43 : Int := 43 ^ 45

/-- `φ₀`: the images of `η₀, …, η₃` modulo `5⁴⁵`. -/
def phi0 : Emb := ⟨24682106433811575708136104186583, 23070920241000295164663923003055, 13933518051528095016434261758146, 23578583564872056415300623161590⟩
/-- `ψ₀`: the images of `η₀, …, η₃` modulo `43⁴⁵`. -/
def psi0 : Emb := ⟨2235479957627624641253081843804044967474830040050580945024314530226092699, 19555744282312576438108365290151578789418657175148683231346583735510275017, 15286093867033958110082045931477218525313769539009431989157842191247383652, 27059955804303770099160690140594052639215958515058019876952842644901633517⟩

/-- `φ_r = φ₀ ∘ σʳ`, where `σ η_k = η_(k+1)`. -/
def phi : Nat → Emb
  | 0 => phi0
  | 1 => phi0.rot
  | 2 => phi0.rot.rot
  | _ => phi0.rot.rot.rot

def psi : Nat → Emb
  | 0 => psi0
  | 1 => psi0.rot
  | 2 => psi0.rot.rot
  | _ => psi0.rot.rot.rot

theorem phi_hom : ∀ r, r < 4 → (phi r).IsHom q5 := by decide +kernel
theorem psi_hom : ∀ r, r < 4 → (psi r).IsHom q43 := by decide +kernel

def w5_0 : Emb := ⟨8870437824056091223026257575321, 5312127042918255810857373792070, 5789301911206385874931243367398, 8449842652223274526030095968335⟩
def w5_1 : Emb := ⟨5312127042918255810857373792070, 5789301911206385874931243367398, 8449842652223274526030095968335, 8870437824056091223026257575321⟩
def w5_2 : Emb := ⟨5789301911206385874931243367398, 8449842652223274526030095968335, 8870437824056091223026257575321, 5312127042918255810857373792070⟩
def w5_3 : Emb := ⟨8449842652223274526030095968335, 8870437824056091223026257575321, 5312127042918255810857373792070, 5789301911206385874931243367398⟩

theorem w5_0_inv :
    (w5_0.l0 * (phi 0).l0 + w5_0.l1 * (phi 1).l0 + w5_0.l2 * (phi 2).l0 + w5_0.l3 * (phi 3).l0 - 1) % q5 = 0 ∧
    (w5_0.l0 * (phi 0).l1 + w5_0.l1 * (phi 1).l1 + w5_0.l2 * (phi 2).l1 + w5_0.l3 * (phi 3).l1 - 0) % q5 = 0 ∧
    (w5_0.l0 * (phi 0).l2 + w5_0.l1 * (phi 1).l2 + w5_0.l2 * (phi 2).l2 + w5_0.l3 * (phi 3).l2 - 0) % q5 = 0 ∧
    (w5_0.l0 * (phi 0).l3 + w5_0.l1 * (phi 1).l3 + w5_0.l2 * (phi 2).l3 + w5_0.l3 * (phi 3).l3 - 0) % q5 = 0 := by
  decide +kernel

theorem w5_1_inv :
    (w5_1.l0 * (phi 0).l0 + w5_1.l1 * (phi 1).l0 + w5_1.l2 * (phi 2).l0 + w5_1.l3 * (phi 3).l0 - 0) % q5 = 0 ∧
    (w5_1.l0 * (phi 0).l1 + w5_1.l1 * (phi 1).l1 + w5_1.l2 * (phi 2).l1 + w5_1.l3 * (phi 3).l1 - 1) % q5 = 0 ∧
    (w5_1.l0 * (phi 0).l2 + w5_1.l1 * (phi 1).l2 + w5_1.l2 * (phi 2).l2 + w5_1.l3 * (phi 3).l2 - 0) % q5 = 0 ∧
    (w5_1.l0 * (phi 0).l3 + w5_1.l1 * (phi 1).l3 + w5_1.l2 * (phi 2).l3 + w5_1.l3 * (phi 3).l3 - 0) % q5 = 0 := by
  decide +kernel

theorem w5_2_inv :
    (w5_2.l0 * (phi 0).l0 + w5_2.l1 * (phi 1).l0 + w5_2.l2 * (phi 2).l0 + w5_2.l3 * (phi 3).l0 - 0) % q5 = 0 ∧
    (w5_2.l0 * (phi 0).l1 + w5_2.l1 * (phi 1).l1 + w5_2.l2 * (phi 2).l1 + w5_2.l3 * (phi 3).l1 - 0) % q5 = 0 ∧
    (w5_2.l0 * (phi 0).l2 + w5_2.l1 * (phi 1).l2 + w5_2.l2 * (phi 2).l2 + w5_2.l3 * (phi 3).l2 - 1) % q5 = 0 ∧
    (w5_2.l0 * (phi 0).l3 + w5_2.l1 * (phi 1).l3 + w5_2.l2 * (phi 2).l3 + w5_2.l3 * (phi 3).l3 - 0) % q5 = 0 := by
  decide +kernel

theorem w5_3_inv :
    (w5_3.l0 * (phi 0).l0 + w5_3.l1 * (phi 1).l0 + w5_3.l2 * (phi 2).l0 + w5_3.l3 * (phi 3).l0 - 0) % q5 = 0 ∧
    (w5_3.l0 * (phi 0).l1 + w5_3.l1 * (phi 1).l1 + w5_3.l2 * (phi 2).l1 + w5_3.l3 * (phi 3).l1 - 0) % q5 = 0 ∧
    (w5_3.l0 * (phi 0).l2 + w5_3.l1 * (phi 1).l2 + w5_3.l2 * (phi 2).l2 + w5_3.l3 * (phi 3).l2 - 0) % q5 = 0 ∧
    (w5_3.l0 * (phi 0).l3 + w5_3.l1 * (phi 1).l3 + w5_3.l2 * (phi 2).l3 + w5_3.l3 * (phi 3).l3 - 1) % q5 = 0 := by
  decide +kernel

def w43_0 : Emb := ⟨19042156066963553453317159378198431474151689427871705747303439437249256768, 149502518255821934249506575362398080879646179641204529706921782568517312, 25702695240471146398149482675584275838511922304209323171408503256447052469, 19242920085587407502888034576881789527879957357544482594062718625620558336⟩
def w43_1 : Emb := ⟨149502518255821934249506575362398080879646179641204529706921782568517312, 25702695240471146398149482675584275838511922304209323171408503256447052469, 19242920085587407502888034576881789527879957357544482594062718625620558336, 19042156066963553453317159378198431474151689427871705747303439437249256768⟩
def w43_2 : Emb := ⟨25702695240471146398149482675584275838511922304209323171408503256447052469, 19242920085587407502888034576881789527879957357544482594062718625620558336, 19042156066963553453317159378198431474151689427871705747303439437249256768, 149502518255821934249506575362398080879646179641204529706921782568517312⟩
def w43_3 : Emb := ⟨19242920085587407502888034576881789527879957357544482594062718625620558336, 19042156066963553453317159378198431474151689427871705747303439437249256768, 149502518255821934249506575362398080879646179641204529706921782568517312, 25702695240471146398149482675584275838511922304209323171408503256447052469⟩

theorem w43_0_inv :
    (w43_0.l0 * (psi 0).l0 + w43_0.l1 * (psi 1).l0 + w43_0.l2 * (psi 2).l0 + w43_0.l3 * (psi 3).l0 - 1) % q43 = 0 ∧
    (w43_0.l0 * (psi 0).l1 + w43_0.l1 * (psi 1).l1 + w43_0.l2 * (psi 2).l1 + w43_0.l3 * (psi 3).l1 - 0) % q43 = 0 ∧
    (w43_0.l0 * (psi 0).l2 + w43_0.l1 * (psi 1).l2 + w43_0.l2 * (psi 2).l2 + w43_0.l3 * (psi 3).l2 - 0) % q43 = 0 ∧
    (w43_0.l0 * (psi 0).l3 + w43_0.l1 * (psi 1).l3 + w43_0.l2 * (psi 2).l3 + w43_0.l3 * (psi 3).l3 - 0) % q43 = 0 := by
  decide +kernel

theorem w43_1_inv :
    (w43_1.l0 * (psi 0).l0 + w43_1.l1 * (psi 1).l0 + w43_1.l2 * (psi 2).l0 + w43_1.l3 * (psi 3).l0 - 0) % q43 = 0 ∧
    (w43_1.l0 * (psi 0).l1 + w43_1.l1 * (psi 1).l1 + w43_1.l2 * (psi 2).l1 + w43_1.l3 * (psi 3).l1 - 1) % q43 = 0 ∧
    (w43_1.l0 * (psi 0).l2 + w43_1.l1 * (psi 1).l2 + w43_1.l2 * (psi 2).l2 + w43_1.l3 * (psi 3).l2 - 0) % q43 = 0 ∧
    (w43_1.l0 * (psi 0).l3 + w43_1.l1 * (psi 1).l3 + w43_1.l2 * (psi 2).l3 + w43_1.l3 * (psi 3).l3 - 0) % q43 = 0 := by
  decide +kernel

theorem w43_2_inv :
    (w43_2.l0 * (psi 0).l0 + w43_2.l1 * (psi 1).l0 + w43_2.l2 * (psi 2).l0 + w43_2.l3 * (psi 3).l0 - 0) % q43 = 0 ∧
    (w43_2.l0 * (psi 0).l1 + w43_2.l1 * (psi 1).l1 + w43_2.l2 * (psi 2).l1 + w43_2.l3 * (psi 3).l1 - 0) % q43 = 0 ∧
    (w43_2.l0 * (psi 0).l2 + w43_2.l1 * (psi 1).l2 + w43_2.l2 * (psi 2).l2 + w43_2.l3 * (psi 3).l2 - 1) % q43 = 0 ∧
    (w43_2.l0 * (psi 0).l3 + w43_2.l1 * (psi 1).l3 + w43_2.l2 * (psi 2).l3 + w43_2.l3 * (psi 3).l3 - 0) % q43 = 0 := by
  decide +kernel

theorem w43_3_inv :
    (w43_3.l0 * (psi 0).l0 + w43_3.l1 * (psi 1).l0 + w43_3.l2 * (psi 2).l0 + w43_3.l3 * (psi 3).l0 - 0) % q43 = 0 ∧
    (w43_3.l0 * (psi 0).l1 + w43_3.l1 * (psi 1).l1 + w43_3.l2 * (psi 2).l1 + w43_3.l3 * (psi 3).l1 - 0) % q43 = 0 ∧
    (w43_3.l0 * (psi 0).l2 + w43_3.l1 * (psi 1).l2 + w43_3.l2 * (psi 2).l2 + w43_3.l3 * (psi 3).l2 - 0) % q43 = 0 ∧
    (w43_3.l0 * (psi 0).l3 + w43_3.l1 * (psi 1).l3 + w43_3.l2 * (psi 2).l3 + w43_3.l3 * (psi 3).l3 - 1) % q43 = 0 := by
  decide +kernel

def BU : Int := 13271389142651293751447544210577927409740162420656513807215051401868094546
def BV : Int := -11762132780137616039611125528443

theorem bezout : BU * q5 + BV * q43 = 1 := by decide

/-! ### The generators -/

def piList : List OM := [
  ⟨-1037669780513228, -2107929476324961, -1524000962686864, -1523673065779182⟩,
  ⟨-521849986680483, -1521301326988360, -613369877697954, -897874367374580⟩,
  ⟨375581100064747, -415193072627385, 666435578574911, 180908486684595⟩,
  ⟨-1523673065779182, -1037669780513228, -2107929476324961, -1524000962686864⟩,
  ⟨-415193072627385, 666435578574911, 180908486684595, 375581100064747⟩,
  ⟨281921386718750, -696533203125000, 95184326171875, -448242187500000⟩,
  ⟨448242187500000, -281921386718750, 696533203125000, -95184326171875⟩,
  ⟨-897874367374580, -521849986680483, -1521301326988360, -613369877697954⟩,
  ⟨-1521301326988360, -613369877697954, -897874367374580, -521849986680483⟩,
  ⟨696533203125000, -95184326171875, 448242187500000, -281921386718750⟩,
  ⟨95184326171875, -448242187500000, 281921386718750, -696533203125000⟩,
  ⟨-180908486684595, -375581100064747, 415193072627385, -666435578574911⟩,
  ⟨-2107929476324961, -1524000962686864, -1523673065779182, -1037669780513228⟩,
  ⟨666435578574911, 180908486684595, 375581100064747, -415193072627385⟩,
  ⟨-613369877697954, -897874367374580, -521849986680483, -1521301326988360⟩,
  ⟨-1524000962686864, -1523673065779182, -1037669780513228, -2107929476324961⟩]
/-- The generator of `Π 𝔭_r^(15 s_r)`, `s = (s₀, s₁, 3 - s₀, 3 - s₁)`. -/
def pi (s0 s1 : Nat) : OM := piList.getD (4 * s0 + s1) 0

def nuList : List OM := [
  ⟨-3448618500102260062366867583650965942, -2281813626902876830963462940180257640, 2098137613012308171339665490730865164, 429046115284076506459070247820152983⟩,
  ⟨82933682322684365994950608762279572823, 78477039715461014616373524102688223744, 87806614649118087430905924704024212734, 67999470544490589648500214252178297870⟩,
  ⟨229528708220999401211895216508557381095, 177562022280394961124185539453330182044, 216579595017996620721404149419382814432, 206800347961367824061236027138913121611⟩,
  ⟨-73942062634418578143671038859104206721, -88868388765668862830931616905210433182, -81199083394089281340015037282760165120, -92016604078938016722423733041104418854⟩,
  ⟨-19216853462587503501845314967621077102, -29001789945212607086665417849837675197, -36490430876536756999901298256853383757, -36711652913229279951280816688557083221⟩,
  ⟨-429046115284076506459070247820152983, 3448618500102260062366867583650965942, 2281813626902876830963462940180257640, -2098137613012308171339665490730865164⟩,
  ⟨29001789945212607086665417849837675197, 36490430876536756999901298256853383757, 36711652913229279951280816688557083221, 19216853462587503501845314967621077102⟩,
  ⟨-71765598533252322988344734504903113093, -56801536431889056470884744030191259088, -68913900580714841612429019403205931441, -63532405628553927818771801813821601518⟩,
  ⟨38812353360305938998608825068939955363, 50208353302093850858576134062670624223, 52251490798117393169926195976730368422, 56431091758647110712245897454097719156⟩,
  ⟨9459107795116866196117639647121710460, 4505500931731989408601114545093110413, 6882459759647191043292434138559805538, 9674801463185549727723451182282250596⟩,
  ⟨-63532405628553927818771801813821601518, -71765598533252322988344734504903113093, -56801536431889056470884744030191259088, -68913900580714841612429019403205931441⟩,
  ⟨-67999470544490589648500214252178297870, -82933682322684365994950608762279572823, -78477039715461014616373524102688223744, -87806614649118087430905924704024212734⟩,
  ⟨-88868388765668862830931616905210433182, -81199083394089281340015037282760165120, -92016604078938016722423733041104418854, -73942062634418578143671038859104206721⟩,
  ⟨-4505500931731989408601114545093110413, -6882459759647191043292434138559805538, -9674801463185549727723451182282250596, -9459107795116866196117639647121710460⟩,
  ⟨-93787276667774448010353527062733726406, -82656622427101051355641238353697905270, -95364418244241285604243191230346948607, -79886091212924237303823957929782301456⟩,
  ⟨-79886091212924237303823957929782301456, -93787276667774448010353527062733726406, -82656622427101051355641238353697905270, -95364418244241285604243191230346948607⟩,
  ⟨-56431091758647110712245897454097719156, -38812353360305938998608825068939955363, -50208353302093850858576134062670624223, -52251490798117393169926195976730368422⟩,
  ⟨206800347961367824061236027138913121611, 229528708220999401211895216508557381095, 177562022280394961124185539453330182044, 216579595017996620721404149419382814432⟩,
  ⟨-177562022280394961124185539453330182044, -216579595017996620721404149419382814432, -206800347961367824061236027138913121611, -229528708220999401211895216508557381095⟩,
  ⟨-50208353302093850858576134062670624223, -52251490798117393169926195976730368422, -56431091758647110712245897454097719156, -38812353360305938998608825068939955363⟩,
  ⟨82656622427101051355641238353697905270, 95364418244241285604243191230346948607, 79886091212924237303823957929782301456, 93787276667774448010353527062733726406⟩,
  ⟨-95364418244241285604243191230346948607, -79886091212924237303823957929782301456, -93787276667774448010353527062733726406, -82656622427101051355641238353697905270⟩,
  ⟨9674801463185549727723451182282250596, 9459107795116866196117639647121710460, 4505500931731989408601114545093110413, 6882459759647191043292434138559805538⟩,
  ⟨92016604078938016722423733041104418854, 73942062634418578143671038859104206721, 88868388765668862830931616905210433182, 81199083394089281340015037282760165120⟩,
  ⟨-78477039715461014616373524102688223744, -87806614649118087430905924704024212734, -67999470544490589648500214252178297870, -82933682322684365994950608762279572823⟩,
  ⟨-56801536431889056470884744030191259088, -68913900580714841612429019403205931441, -63532405628553927818771801813821601518, -71765598533252322988344734504903113093⟩,
  ⟨-6882459759647191043292434138559805538, -9674801463185549727723451182282250596, -9459107795116866196117639647121710460, -4505500931731989408601114545093110413⟩,
  ⟨-52251490798117393169926195976730368422, -56431091758647110712245897454097719156, -38812353360305938998608825068939955363, -50208353302093850858576134062670624223⟩,
  ⟨68913900580714841612429019403205931441, 63532405628553927818771801813821601518, 71765598533252322988344734504903113093, 56801536431889056470884744030191259088⟩,
  ⟨-36711652913229279951280816688557083221, -19216853462587503501845314967621077102, -29001789945212607086665417849837675197, -36490430876536756999901298256853383757⟩,
  ⟨2281813626902876830963462940180257640, -2098137613012308171339665490730865164, -429046115284076506459070247820152983, 3448618500102260062366867583650965942⟩,
  ⟨36490430876536756999901298256853383757, 36711652913229279951280816688557083221, 19216853462587503501845314967621077102, 29001789945212607086665417849837675197⟩,
  ⟨-81199083394089281340015037282760165120, -92016604078938016722423733041104418854, -73942062634418578143671038859104206721, -88868388765668862830931616905210433182⟩,
  ⟨-216579595017996620721404149419382814432, -206800347961367824061236027138913121611, -229528708220999401211895216508557381095, -177562022280394961124185539453330182044⟩,
  ⟨-87806614649118087430905924704024212734, -67999470544490589648500214252178297870, -82933682322684365994950608762279572823, -78477039715461014616373524102688223744⟩,
  ⟨2098137613012308171339665490730865164, 429046115284076506459070247820152983, -3448618500102260062366867583650965942, -2281813626902876830963462940180257640⟩]
def nu (t0 t1 : Nat) : OM := nuList.getD (6 * t0 + t1) 0

def gamList : List OM := [⟨-25, -29, -25, -29⟩, ⟨-29, -25, -29, -25⟩, ⟨-3157, -3664, -3157, -3664⟩, ⟨-535, -461, -535, -461⟩, ⟨-293, -340, -293, -340⟩, ⟨-3664, -3157, -3664, -3157⟩, ⟨-340, -293, -340, -293⟩, ⟨-461, -535, -461, -535⟩]
def gam (i : Nat) : OM := gamList.getD i 0

/-- The index of `γ` for `ν t₀ t₁`. -/
def gidx (t0 t1 : Nat) : Nat := [0, 3, 5, 7, 4, 1, 6, 6, 4, 1, 4, 7, 3, 0, 3, 7, 6, 2, 2, 6, 7, 3, 0, 3, 7, 4, 1, 4, 6, 6, 1, 4, 7, 5, 3, 0].getD (6 * t0 + t1) 0

theorem pi_norm : ∀ s0, s0 < 4 → ∀ s1, s1 < 4 → pi s0 s1 * conj (pi s0 s1) = (q5 : OM) := by
  decide +kernel

/-- The exponent of `5` in `π̄` at `φ_r`. -/
def epi (s0 s1 r : Nat) : Nat := [45 - 15 * s0, 45 - 15 * s1, 15 * s0, 15 * s1].getD r 0

theorem pi_val : ∀ s0, s0 < 4 → ∀ s1, s1 < 4 → ∀ r, r < 4 →
    (phi r).ev (conj (pi s0 s1)) % 5 ^ epi s0 s1 r = 0 := by
  decide +kernel

theorem nu_norm : ∀ t0, t0 < 6 → ∀ t1, t1 < 6 →
    nu t0 t1 * conj (nu t0 t1) = (q43 : OM) * gam (gidx t0 t1) := by
  decide +kernel

/-- The exponent of `43` in `ν̄` at `ψ_r`. -/
def enu (t0 t1 r : Nat) : Nat := [45 - 9 * t0, 45 - 9 * t1, 9 * t0, 9 * t1].getD r 0

theorem nu_val : ∀ t0, t0 < 6 → ∀ t1, t1 < 6 → ∀ r, r < 4 →
    (psi r).ev (conj (nu t0 t1)) % 43 ^ enu t0 t1 r = 0 := by
  decide +kernel

theorem gidx_lt : ∀ t0, t0 < 6 → ∀ t1, t1 < 6 → gidx t0 t1 < 8 := by decide

/-! ### No element of norm `γ` -/

/-- `γ' = ⟨-29, -25, -29, -25⟩`, the Galois conjugate of `gam 0` in `ℚ(√181)`. -/
def gp0 : OM := ⟨-29, -25, -29, -25⟩

theorem sos0 (x : OM) : 38 * tr (gp0 * (x * conj x)) =
    1 * ((-96 * x.v0 + 85 * x.v1 - 96 * x.v2 + 85 * x.v3) * (-96 * x.v0 + 85 * x.v1 - 96 * x.v2 + 85 * x.v3)) + 3439 * ((2 * x.v0 - 5 * x.v1 - 2 * x.v2 + 5 * x.v3) * (2 * x.v0 - 5 * x.v1 - 2 * x.v2 + 5 * x.v3)) + 905 * ((7 * x.v0 - 6 * x.v1 + 7 * x.v2 - 6 * x.v3) * (7 * x.v0 - 6 * x.v1 + 7 * x.v2 - 6 * x.v3)) + 17195 * ((-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) * (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3)) := by
  simp only [gp0, conj, tr, mul_def]; grind

def box0 (y0 y1 y2 y3 : Int) : OM := ⟨6 * y0 + -4 * y1 + 7 * y2 + 1 * y3, 7 * y0 + -4 * y1 + 8 * y2 + 3 * y3, 6 * y0 + -2 * y1 + 7 * y2 + 6 * y3, 7 * y0 + -3 * y1 + 8 * y2 + 5 * y3⟩

theorem box0_ok : ∀ i0 : Nat, i0 < 1 → ∀ i1 : Nat, i1 < 1 → ∀ i2 : Nat, i2 < 1 →
    ∀ i3 : Nat, i3 < 1 →
    box0 ((i0 : Int) - 0) ((i1 : Int) - 0) ((i2 : Int) - 0) ((i3 : Int) - 0) *
      conj (box0 ((i0 : Int) - 0) ((i1 : Int) - 0) ((i2 : Int) - 0) ((i3 : Int) - 0)) ≠ gam 0 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem noSol0 (x : OM) (h : x * conj x = gam 0) : False := by
  have hQ : tr (gp0 * (x * conj x)) = 20 := by rw [h]; decide
  have hS := sos0 x
  rw [hQ] at hS

  have s0 := sq_nonneg' (-96 * x.v0 + 85 * x.v1 - 96 * x.v2 + 85 * x.v3)
  have s1 := sq_nonneg' (2 * x.v0 - 5 * x.v1 - 2 * x.v2 + 5 * x.v3)
  have s2 := sq_nonneg' (7 * x.v0 - 6 * x.v1 + 7 * x.v2 - 6 * x.v3)
  have s3 := sq_nonneg' (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3)
  have b0 := le_of_sq_lt (-96 * x.v0 + 85 * x.v1 - 96 * x.v2 + 85 * x.v3) 27 (by decide) (by omega)
  have b1 := le_of_sq_lt (2 * x.v0 - 5 * x.v1 - 2 * x.v2 + 5 * x.v3) 0 (by decide) (by omega)
  have b2 := le_of_sq_lt (7 * x.v0 - 6 * x.v1 + 7 * x.v2 - 6 * x.v3) 0 (by decide) (by omega)
  have b3 := le_of_sq_lt (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) 0 (by decide) (by omega)
  have hx : x = box0 (-3 * x.v0 + x.v1 - 5 * x.v2 + 6 * x.v3) (2 * x.v0 - 5 * x.v1 - 2 * x.v2 + 5 * x.v3) (4 * x.v0 - 4 * x.v1 + 3 * x.v2 - 2 * x.v3) (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) := by
    ext <;> simp only [box0] <;> omega
  have := box0_ok ((-3 * x.v0 + x.v1 - 5 * x.v2 + 6 * x.v3) + 0).toNat (by omega) ((2 * x.v0 - 5 * x.v1 - 2 * x.v2 + 5 * x.v3) + 0).toNat (by omega)
    ((4 * x.v0 - 4 * x.v1 + 3 * x.v2 - 2 * x.v3) + 0).toNat (by omega) ((-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) + 0).toNat (by omega)
  simp only [Int.toNat_of_nonneg (show (0 : Int) ≤ (-3 * x.v0 + x.v1 - 5 * x.v2 + 6 * x.v3) + 0 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (2 * x.v0 - 5 * x.v1 - 2 * x.v2 + 5 * x.v3) + 0 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (4 * x.v0 - 4 * x.v1 + 3 * x.v2 - 2 * x.v3) + 0 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) + 0 by omega), Int.add_sub_cancel] at this
  exact this (hx ▸ h)

/-- `γ' = ⟨-25, -29, -25, -29⟩`, the Galois conjugate of `gam 1` in `ℚ(√181)`. -/
def gp1 : OM := ⟨-25, -29, -25, -29⟩

theorem sos1 (x : OM) : 38 * tr (gp1 * (x * conj x)) =
    1 * ((-85 * x.v0 + 96 * x.v1 - 85 * x.v2 + 96 * x.v3) * (-85 * x.v0 + 96 * x.v1 - 85 * x.v2 + 96 * x.v3)) + 3439 * ((5 * x.v0 + 2 * x.v1 - 5 * x.v2 - 2 * x.v3) * (5 * x.v0 + 2 * x.v1 - 5 * x.v2 - 2 * x.v3)) + 905 * ((-6 * x.v0 + 7 * x.v1 - 6 * x.v2 + 7 * x.v3) * (-6 * x.v0 + 7 * x.v1 - 6 * x.v2 + 7 * x.v3)) + 17195 * ((-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3) * (-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3)) := by
  simp only [gp1, conj, tr, mul_def]; grind

def box1 (y0 y1 y2 y3 : Int) : OM := ⟨-7 * y0 + -3 * y1 + 8 * y2 + -3 * y3, -6 * y0 + -4 * y1 + 7 * y2 + -6 * y3, -7 * y0 + -4 * y1 + 8 * y2 + -5 * y3, -6 * y0 + -2 * y1 + 7 * y2 + -1 * y3⟩

theorem box1_ok : ∀ i0 : Nat, i0 < 1 → ∀ i1 : Nat, i1 < 1 → ∀ i2 : Nat, i2 < 1 →
    ∀ i3 : Nat, i3 < 1 →
    box1 ((i0 : Int) - 0) ((i1 : Int) - 0) ((i2 : Int) - 0) ((i3 : Int) - 0) *
      conj (box1 ((i0 : Int) - 0) ((i1 : Int) - 0) ((i2 : Int) - 0) ((i3 : Int) - 0)) ≠ gam 1 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem noSol1 (x : OM) (h : x * conj x = gam 1) : False := by
  have hQ : tr (gp1 * (x * conj x)) = 20 := by rw [h]; decide
  have hS := sos1 x
  rw [hQ] at hS

  have s0 := sq_nonneg' (-85 * x.v0 + 96 * x.v1 - 85 * x.v2 + 96 * x.v3)
  have s1 := sq_nonneg' (5 * x.v0 + 2 * x.v1 - 5 * x.v2 - 2 * x.v3)
  have s2 := sq_nonneg' (-6 * x.v0 + 7 * x.v1 - 6 * x.v2 + 7 * x.v3)
  have s3 := sq_nonneg' (-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3)
  have b0 := le_of_sq_lt (-85 * x.v0 + 96 * x.v1 - 85 * x.v2 + 96 * x.v3) 27 (by decide) (by omega)
  have b1 := le_of_sq_lt (5 * x.v0 + 2 * x.v1 - 5 * x.v2 - 2 * x.v3) 0 (by decide) (by omega)
  have b2 := le_of_sq_lt (-6 * x.v0 + 7 * x.v1 - 6 * x.v2 + 7 * x.v3) 0 (by decide) (by omega)
  have b3 := le_of_sq_lt (-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3) 0 (by decide) (by omega)
  have hx : x = box1 (-6 * x.v0 + 3 * x.v1 - x.v2 + 5 * x.v3) (5 * x.v0 + 2 * x.v1 - 5 * x.v2 - 2 * x.v3) (-4 * x.v0 + 3 * x.v1 - 2 * x.v2 + 4 * x.v3) (-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3) := by
    ext <;> simp only [box1] <;> omega
  have := box1_ok ((-6 * x.v0 + 3 * x.v1 - x.v2 + 5 * x.v3) + 0).toNat (by omega) ((5 * x.v0 + 2 * x.v1 - 5 * x.v2 - 2 * x.v3) + 0).toNat (by omega)
    ((-4 * x.v0 + 3 * x.v1 - 2 * x.v2 + 4 * x.v3) + 0).toNat (by omega) ((-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3) + 0).toNat (by omega)
  simp only [Int.toNat_of_nonneg (show (0 : Int) ≤ (-6 * x.v0 + 3 * x.v1 - x.v2 + 5 * x.v3) + 0 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (5 * x.v0 + 2 * x.v1 - 5 * x.v2 - 2 * x.v3) + 0 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-4 * x.v0 + 3 * x.v1 - 2 * x.v2 + 4 * x.v3) + 0 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3) + 0 by omega), Int.add_sub_cancel] at this
  exact this (hx ▸ h)

/-- `γ' = ⟨-3664, -3157, -3664, -3157⟩`, the Galois conjugate of `gam 2` in `ℚ(√181)`. -/
def gp2 : OM := ⟨-3664, -3157, -3664, -3157⟩

theorem sos2 (x : OM) : 4620 * tr (gp2 * (x * conj x)) =
    30 * ((-4570 * x.v0 + 3937 * x.v1 - 4570 * x.v2 + 3937 * x.v3) * (-4570 * x.v0 + 3937 * x.v1 - 4570 * x.v2 + 3937 * x.v3)) + 181 * ((-1432 * x.v0 + 2347 * x.v1 + 185 * x.v2 - 1272 * x.v3) * (-1432 * x.v0 + 2347 * x.v1 + 185 * x.v2 - 1272 * x.v3)) + 599291 * ((4 * x.v0 + 11 * x.v1 + 25 * x.v2 - 36 * x.v3) * (4 * x.v0 + 11 * x.v1 + 25 * x.v2 - 36 * x.v3)) + 17978730 * ((-4 * x.v0 + 9 * x.v1 + 4 * x.v2 - 9 * x.v3) * (-4 * x.v0 + 9 * x.v1 + 4 * x.v2 - 9 * x.v3)) := by
  simp only [gp2, conj, tr, mul_def]; grind

def box2 (y0 y1 y2 y3 : Int) : OM := ⟨-25 * y0 + 11 * y1 + -20 * y2 + 11 * y3, -29 * y0 + 16 * y1 + -20 * y2 + -4 * y3, -25 * y0 + 20 * y1 + -11 * y2 + -36 * y3, -29 * y0 + 20 * y1 + -16 * y2 + -25 * y3⟩

theorem box2_ok : ∀ i0 : Nat, i0 < 5 → ∀ i1 : Nat, i1 < 3 → ∀ i2 : Nat, i2 < 3 →
    ∀ i3 : Nat, i3 < 1 →
    box2 ((i0 : Int) - 2) ((i1 : Int) - 1) ((i2 : Int) - 1) ((i3 : Int) - 0) *
      conj (box2 ((i0 : Int) - 2) ((i1 : Int) - 1) ((i2 : Int) - 1) ((i3 : Int) - 0)) ≠ gam 2 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem noSol2 (x : OM) (h : x * conj x = gam 2) : False := by
  have hQ : tr (gp2 * (x * conj x)) = 172 := by rw [h]; decide
  have hS := sos2 x
  rw [hQ] at hS

  have s0 := sq_nonneg' (-4570 * x.v0 + 3937 * x.v1 - 4570 * x.v2 + 3937 * x.v3)
  have s1 := sq_nonneg' (-1432 * x.v0 + 2347 * x.v1 + 185 * x.v2 - 1272 * x.v3)
  have s2 := sq_nonneg' (4 * x.v0 + 11 * x.v1 + 25 * x.v2 - 36 * x.v3)
  have s3 := sq_nonneg' (-4 * x.v0 + 9 * x.v1 + 4 * x.v2 - 9 * x.v3)
  have b0 := le_of_sq_lt (-4570 * x.v0 + 3937 * x.v1 - 4570 * x.v2 + 3937 * x.v3) 162 (by decide) (by omega)
  have b1 := le_of_sq_lt (-1432 * x.v0 + 2347 * x.v1 + 185 * x.v2 - 1272 * x.v3) 66 (by decide) (by omega)
  have b2 := le_of_sq_lt (4 * x.v0 + 11 * x.v1 + 25 * x.v2 - 36 * x.v3) 1 (by decide) (by omega)
  have b3 := le_of_sq_lt (-4 * x.v0 + 9 * x.v1 + 4 * x.v2 - 9 * x.v3) 0 (by decide) (by omega)
  have hx : x = box2 (-16 * x.v0 + 11 * x.v1 - 20 * x.v2 + 20 * x.v3) (-25 * x.v0 + 36 * x.v1 - 4 * x.v2 - 11 * x.v3) (4 * x.v0 + 11 * x.v1 + 25 * x.v2 - 36 * x.v3) (-4 * x.v0 + 9 * x.v1 + 4 * x.v2 - 9 * x.v3) := by
    ext <;> simp only [box2] <;> omega
  have := box2_ok ((-16 * x.v0 + 11 * x.v1 - 20 * x.v2 + 20 * x.v3) + 2).toNat (by omega) ((-25 * x.v0 + 36 * x.v1 - 4 * x.v2 - 11 * x.v3) + 1).toNat (by omega)
    ((4 * x.v0 + 11 * x.v1 + 25 * x.v2 - 36 * x.v3) + 1).toNat (by omega) ((-4 * x.v0 + 9 * x.v1 + 4 * x.v2 - 9 * x.v3) + 0).toNat (by omega)
  simp only [Int.toNat_of_nonneg (show (0 : Int) ≤ (-16 * x.v0 + 11 * x.v1 - 20 * x.v2 + 20 * x.v3) + 2 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-25 * x.v0 + 36 * x.v1 - 4 * x.v2 - 11 * x.v3) + 1 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (4 * x.v0 + 11 * x.v1 + 25 * x.v2 - 36 * x.v3) + 1 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-4 * x.v0 + 9 * x.v1 + 4 * x.v2 - 9 * x.v3) + 0 by omega), Int.add_sub_cancel] at this
  exact this (hx ▸ h)

/-- `γ' = ⟨-461, -535, -461, -535⟩`, the Galois conjugate of `gam 3` in `ℚ(√181)`. -/
def gp3 : OM := ⟨-461, -535, -461, -535⟩

theorem sos3 (x : OM) : 1958 * tr (gp3 * (x * conj x)) =
    11 * ((-1427 * x.v0 + 1650 * x.v1 - 1427 * x.v2 + 1650 * x.v3) * (-1427 * x.v0 + 1650 * x.v1 - 1427 * x.v2 + 1650 * x.v3)) + 428065 * ((-6 * x.v0 + 7 * x.v1 - 6 * x.v2 + 7 * x.v3) * (-6 * x.v0 + 7 * x.v1 - 6 * x.v2 + 7 * x.v3)) + 16109 * ((91 * x.v0 + 40 * x.v1 - 91 * x.v2 - 40 * x.v3) * (91 * x.v0 + 40 * x.v1 - 91 * x.v2 - 40 * x.v3)) + 3463435 * ((2 * x.v0 + x.v1 - 2 * x.v2 - x.v3) * (2 * x.v0 + x.v1 - 2 * x.v2 - x.v3)) := by
  simp only [gp3, conj, tr, mul_def]; grind

def box3 (y0 y1 y2 y3 : Int) : OM := ⟨-7 * y0 + 22 * y1 + -3 * y2 + -13 * y3, -6 * y0 + 19 * y1 + -4 * y2 + -5 * y3, -7 * y0 + 22 * y1 + -4 * y2 + -9 * y3, -6 * y0 + 19 * y1 + -2 * y2 + -14 * y3⟩

theorem box3_ok : ∀ i0 : Nat, i0 < 5 → ∀ i1 : Nat, i1 < 1 → ∀ i2 : Nat, i2 < 1 →
    ∀ i3 : Nat, i3 < 1 →
    box3 ((i0 : Int) - 2) ((i1 : Int) - 0) ((i2 : Int) - 0) ((i3 : Int) - 0) *
      conj (box3 ((i0 : Int) - 2) ((i1 : Int) - 0) ((i2 : Int) - 0) ((i3 : Int) - 0)) ≠ gam 3 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem noSol3 (x : OM) (h : x * conj x = gam 3) : False := by
  have hQ : tr (gp3 * (x * conj x)) = 860 := by rw [h]; decide
  have hS := sos3 x
  rw [hQ] at hS

  have s0 := sq_nonneg' (-1427 * x.v0 + 1650 * x.v1 - 1427 * x.v2 + 1650 * x.v3)
  have s1 := sq_nonneg' (-6 * x.v0 + 7 * x.v1 - 6 * x.v2 + 7 * x.v3)
  have s2 := sq_nonneg' (91 * x.v0 + 40 * x.v1 - 91 * x.v2 - 40 * x.v3)
  have s3 := sq_nonneg' (2 * x.v0 + x.v1 - 2 * x.v2 - x.v3)
  have b0 := le_of_sq_lt (-1427 * x.v0 + 1650 * x.v1 - 1427 * x.v2 + 1650 * x.v3) 391 (by decide) (by omega)
  have b1 := le_of_sq_lt (-6 * x.v0 + 7 * x.v1 - 6 * x.v2 + 7 * x.v3) 1 (by decide) (by omega)
  have b2 := le_of_sq_lt (91 * x.v0 + 40 * x.v1 - 91 * x.v2 - 40 * x.v3) 10 (by decide) (by omega)
  have b3 := le_of_sq_lt (2 * x.v0 + x.v1 - 2 * x.v2 - x.v3) 0 (by decide) (by omega)
  have hx : x = box3 (-14 * x.v0 + 9 * x.v1 - 5 * x.v2 + 13 * x.v3) (-2 * x.v0 + 4 * x.v1 - 4 * x.v2 + 3 * x.v3) (9 * x.v0 + 4 * x.v1 - 9 * x.v2 - 4 * x.v3) (2 * x.v0 + x.v1 - 2 * x.v2 - x.v3) := by
    ext <;> simp only [box3] <;> omega
  have := box3_ok ((-14 * x.v0 + 9 * x.v1 - 5 * x.v2 + 13 * x.v3) + 2).toNat (by omega) ((-2 * x.v0 + 4 * x.v1 - 4 * x.v2 + 3 * x.v3) + 0).toNat (by omega)
    ((9 * x.v0 + 4 * x.v1 - 9 * x.v2 - 4 * x.v3) + 0).toNat (by omega) ((2 * x.v0 + x.v1 - 2 * x.v2 - x.v3) + 0).toNat (by omega)
  simp only [Int.toNat_of_nonneg (show (0 : Int) ≤ (-14 * x.v0 + 9 * x.v1 - 5 * x.v2 + 13 * x.v3) + 2 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-2 * x.v0 + 4 * x.v1 - 4 * x.v2 + 3 * x.v3) + 0 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (9 * x.v0 + 4 * x.v1 - 9 * x.v2 - 4 * x.v3) + 0 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (2 * x.v0 + x.v1 - 2 * x.v2 - x.v3) + 0 by omega), Int.add_sub_cancel] at this
  exact this (hx ▸ h)

/-- `γ' = ⟨-340, -293, -340, -293⟩`, the Galois conjugate of `gam 4` in `ℚ(√181)`. -/
def gp4 : OM := ⟨-340, -293, -340, -293⟩

theorem sos4 (x : OM) : 368 * tr (gp4 * (x * conj x)) =
    2 * ((1065 * x.v0 - 926 * x.v1 + 1065 * x.v2 - 926 * x.v3) * (1065 * x.v0 - 926 * x.v1 + 1065 * x.v2 - 926 * x.v3)) + 4163 * ((-25 * x.v0 + 58 * x.v1 + 25 * x.v2 - 58 * x.v3) * (-25 * x.v0 + 58 * x.v1 + 25 * x.v2 - 58 * x.v3)) + 77830 * ((7 * x.v0 - 6 * x.v1 + 7 * x.v2 - 6 * x.v3) * (7 * x.v0 - 6 * x.v1 + 7 * x.v2 - 6 * x.v3)) + 895045 * ((-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) * (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3)) := by
  simp only [gp4, conj, tr, mul_def]; grind

def box4 (y0 y1 y2 y3 : Int) : OM := ⟨-6 * y0 + -2 * y1 + 13 * y2 + -10 * y3, -7 * y0 + -3 * y1 + 15 * y2 + -9 * y3, -6 * y0 + -4 * y1 + 13 * y2 + -3 * y3, -7 * y0 + -4 * y1 + 15 * y2 + -6 * y3⟩

theorem box4_ok : ∀ i0 : Nat, i0 < 7 → ∀ i1 : Nat, i1 < 3 → ∀ i2 : Nat, i2 < 3 →
    ∀ i3 : Nat, i3 < 1 →
    box4 ((i0 : Int) - 3) ((i1 : Int) - 1) ((i2 : Int) - 1) ((i3 : Int) - 0) *
      conj (box4 ((i0 : Int) - 3) ((i1 : Int) - 1) ((i2 : Int) - 1) ((i3 : Int) - 0)) ≠ gam 4 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem noSol4 (x : OM) (h : x * conj x = gam 4) : False := by
  have hQ : tr (gp4 * (x * conj x)) = 860 := by rw [h]; decide
  have hS := sos4 x
  rw [hQ] at hS

  have s0 := sq_nonneg' (1065 * x.v0 - 926 * x.v1 + 1065 * x.v2 - 926 * x.v3)
  have s1 := sq_nonneg' (-25 * x.v0 + 58 * x.v1 + 25 * x.v2 - 58 * x.v3)
  have s2 := sq_nonneg' (7 * x.v0 - 6 * x.v1 + 7 * x.v2 - 6 * x.v3)
  have s3 := sq_nonneg' (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3)
  have b0 := le_of_sq_lt (1065 * x.v0 - 926 * x.v1 + 1065 * x.v2 - 926 * x.v3) 397 (by decide) (by omega)
  have b1 := le_of_sq_lt (-25 * x.v0 + 58 * x.v1 + 25 * x.v2 - 58 * x.v3) 8 (by decide) (by omega)
  have b2 := le_of_sq_lt (7 * x.v0 - 6 * x.v1 + 7 * x.v2 - 6 * x.v3) 2 (by decide) (by omega)
  have b3 := le_of_sq_lt (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) 0 (by decide) (by omega)
  have hx : x = box4 (9 * x.v0 - 10 * x.v1 + 6 * x.v2 - 3 * x.v3) (-3 * x.v0 + 7 * x.v1 + 3 * x.v2 - 7 * x.v3) (3 * x.v0 - 2 * x.v1 + 4 * x.v2 - 4 * x.v3) (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) := by
    ext <;> simp only [box4] <;> omega
  have := box4_ok ((9 * x.v0 - 10 * x.v1 + 6 * x.v2 - 3 * x.v3) + 3).toNat (by omega) ((-3 * x.v0 + 7 * x.v1 + 3 * x.v2 - 7 * x.v3) + 1).toNat (by omega)
    ((3 * x.v0 - 2 * x.v1 + 4 * x.v2 - 4 * x.v3) + 1).toNat (by omega) ((-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) + 0).toNat (by omega)
  simp only [Int.toNat_of_nonneg (show (0 : Int) ≤ (9 * x.v0 - 10 * x.v1 + 6 * x.v2 - 3 * x.v3) + 3 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-3 * x.v0 + 7 * x.v1 + 3 * x.v2 - 7 * x.v3) + 1 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (3 * x.v0 - 2 * x.v1 + 4 * x.v2 - 4 * x.v3) + 1 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) + 0 by omega), Int.add_sub_cancel] at this
  exact this (hx ▸ h)

/-- `γ' = ⟨-3157, -3664, -3157, -3664⟩`, the Galois conjugate of `gam 5` in `ℚ(√181)`. -/
def gp5 : OM := ⟨-3157, -3664, -3157, -3664⟩

theorem sos5 (x : OM) : 4620 * tr (gp5 * (x * conj x)) =
    30 * ((-3937 * x.v0 + 4570 * x.v1 - 3937 * x.v2 + 4570 * x.v3) * (-3937 * x.v0 + 4570 * x.v1 - 3937 * x.v2 + 4570 * x.v3)) + 181 * ((-2347 * x.v0 - 185 * x.v1 + 1272 * x.v2 + 1432 * x.v3) * (-2347 * x.v0 - 185 * x.v1 + 1272 * x.v2 + 1432 * x.v3)) + 599291 * ((11 * x.v0 + 25 * x.v1 - 36 * x.v2 + 4 * x.v3) * (11 * x.v0 + 25 * x.v1 - 36 * x.v2 + 4 * x.v3)) + 17978730 * ((9 * x.v0 + 4 * x.v1 - 9 * x.v2 - 4 * x.v3) * (9 * x.v0 + 4 * x.v1 - 9 * x.v2 - 4 * x.v3)) := by
  simp only [gp5, conj, tr, mul_def]; grind

def box5 (y0 y1 y2 y3 : Int) : OM := ⟨29 * y0 + -16 * y1 + -20 * y2 + 25 * y3, 25 * y0 + -20 * y1 + -11 * y2 + -11 * y3, 29 * y0 + -20 * y1 + -16 * y2 + 4 * y3, 25 * y0 + -11 * y1 + -20 * y2 + 36 * y3⟩

theorem box5_ok : ∀ i0 : Nat, i0 < 5 → ∀ i1 : Nat, i1 < 3 → ∀ i2 : Nat, i2 < 3 →
    ∀ i3 : Nat, i3 < 1 →
    box5 ((i0 : Int) - 2) ((i1 : Int) - 1) ((i2 : Int) - 1) ((i3 : Int) - 0) *
      conj (box5 ((i0 : Int) - 2) ((i1 : Int) - 1) ((i2 : Int) - 1) ((i3 : Int) - 0)) ≠ gam 5 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem noSol5 (x : OM) (h : x * conj x = gam 5) : False := by
  have hQ : tr (gp5 * (x * conj x)) = 172 := by rw [h]; decide
  have hS := sos5 x
  rw [hQ] at hS

  have s0 := sq_nonneg' (-3937 * x.v0 + 4570 * x.v1 - 3937 * x.v2 + 4570 * x.v3)
  have s1 := sq_nonneg' (-2347 * x.v0 - 185 * x.v1 + 1272 * x.v2 + 1432 * x.v3)
  have s2 := sq_nonneg' (11 * x.v0 + 25 * x.v1 - 36 * x.v2 + 4 * x.v3)
  have s3 := sq_nonneg' (9 * x.v0 + 4 * x.v1 - 9 * x.v2 - 4 * x.v3)
  have b0 := le_of_sq_lt (-3937 * x.v0 + 4570 * x.v1 - 3937 * x.v2 + 4570 * x.v3) 162 (by decide) (by omega)
  have b1 := le_of_sq_lt (-2347 * x.v0 - 185 * x.v1 + 1272 * x.v2 + 1432 * x.v3) 66 (by decide) (by omega)
  have b2 := le_of_sq_lt (11 * x.v0 + 25 * x.v1 - 36 * x.v2 + 4 * x.v3) 1 (by decide) (by omega)
  have b3 := le_of_sq_lt (9 * x.v0 + 4 * x.v1 - 9 * x.v2 - 4 * x.v3) 0 (by decide) (by omega)
  have hx : x = box5 (-20 * x.v0 + 16 * x.v1 - 11 * x.v2 + 20 * x.v3) (-36 * x.v0 + 4 * x.v1 + 11 * x.v2 + 25 * x.v3) (11 * x.v0 + 25 * x.v1 - 36 * x.v2 + 4 * x.v3) (9 * x.v0 + 4 * x.v1 - 9 * x.v2 - 4 * x.v3) := by
    ext <;> simp only [box5] <;> omega
  have := box5_ok ((-20 * x.v0 + 16 * x.v1 - 11 * x.v2 + 20 * x.v3) + 2).toNat (by omega) ((-36 * x.v0 + 4 * x.v1 + 11 * x.v2 + 25 * x.v3) + 1).toNat (by omega)
    ((11 * x.v0 + 25 * x.v1 - 36 * x.v2 + 4 * x.v3) + 1).toNat (by omega) ((9 * x.v0 + 4 * x.v1 - 9 * x.v2 - 4 * x.v3) + 0).toNat (by omega)
  simp only [Int.toNat_of_nonneg (show (0 : Int) ≤ (-20 * x.v0 + 16 * x.v1 - 11 * x.v2 + 20 * x.v3) + 2 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-36 * x.v0 + 4 * x.v1 + 11 * x.v2 + 25 * x.v3) + 1 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (11 * x.v0 + 25 * x.v1 - 36 * x.v2 + 4 * x.v3) + 1 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (9 * x.v0 + 4 * x.v1 - 9 * x.v2 - 4 * x.v3) + 0 by omega), Int.add_sub_cancel] at this
  exact this (hx ▸ h)

/-- `γ' = ⟨-293, -340, -293, -340⟩`, the Galois conjugate of `gam 6` in `ℚ(√181)`. -/
def gp6 : OM := ⟨-293, -340, -293, -340⟩

theorem sos6 (x : OM) : 368 * tr (gp6 * (x * conj x)) =
    2 * ((-926 * x.v0 + 1065 * x.v1 - 926 * x.v2 + 1065 * x.v3) * (-926 * x.v0 + 1065 * x.v1 - 926 * x.v2 + 1065 * x.v3)) + 4163 * ((58 * x.v0 + 25 * x.v1 - 58 * x.v2 - 25 * x.v3) * (58 * x.v0 + 25 * x.v1 - 58 * x.v2 - 25 * x.v3)) + 77830 * ((-6 * x.v0 + 7 * x.v1 - 6 * x.v2 + 7 * x.v3) * (-6 * x.v0 + 7 * x.v1 - 6 * x.v2 + 7 * x.v3)) + 895045 * ((-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3) * (-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3)) := by
  simp only [gp6, conj, tr, mul_def]; grind

def box6 (y0 y1 y2 y3 : Int) : OM := ⟨-7 * y0 + -3 * y1 + 15 * y2 + -6 * y3, -6 * y0 + -4 * y1 + 13 * y2 + -10 * y3, -7 * y0 + -4 * y1 + 15 * y2 + -9 * y3, -6 * y0 + -2 * y1 + 13 * y2 + -3 * y3⟩

theorem box6_ok : ∀ i0 : Nat, i0 < 7 → ∀ i1 : Nat, i1 < 3 → ∀ i2 : Nat, i2 < 3 →
    ∀ i3 : Nat, i3 < 1 →
    box6 ((i0 : Int) - 3) ((i1 : Int) - 1) ((i2 : Int) - 1) ((i3 : Int) - 0) *
      conj (box6 ((i0 : Int) - 3) ((i1 : Int) - 1) ((i2 : Int) - 1) ((i3 : Int) - 0)) ≠ gam 6 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem noSol6 (x : OM) (h : x * conj x = gam 6) : False := by
  have hQ : tr (gp6 * (x * conj x)) = 860 := by rw [h]; decide
  have hS := sos6 x
  rw [hQ] at hS

  have s0 := sq_nonneg' (-926 * x.v0 + 1065 * x.v1 - 926 * x.v2 + 1065 * x.v3)
  have s1 := sq_nonneg' (58 * x.v0 + 25 * x.v1 - 58 * x.v2 - 25 * x.v3)
  have s2 := sq_nonneg' (-6 * x.v0 + 7 * x.v1 - 6 * x.v2 + 7 * x.v3)
  have s3 := sq_nonneg' (-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3)
  have b0 := le_of_sq_lt (-926 * x.v0 + 1065 * x.v1 - 926 * x.v2 + 1065 * x.v3) 397 (by decide) (by omega)
  have b1 := le_of_sq_lt (58 * x.v0 + 25 * x.v1 - 58 * x.v2 - 25 * x.v3) 8 (by decide) (by omega)
  have b2 := le_of_sq_lt (-6 * x.v0 + 7 * x.v1 - 6 * x.v2 + 7 * x.v3) 2 (by decide) (by omega)
  have b3 := le_of_sq_lt (-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3) 0 (by decide) (by omega)
  have hx : x = box6 (-10 * x.v0 + 6 * x.v1 - 3 * x.v2 + 9 * x.v3) (7 * x.v0 + 3 * x.v1 - 7 * x.v2 - 3 * x.v3) (-4 * x.v0 + 3 * x.v1 - 2 * x.v2 + 4 * x.v3) (-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3) := by
    ext <;> simp only [box6] <;> omega
  have := box6_ok ((-10 * x.v0 + 6 * x.v1 - 3 * x.v2 + 9 * x.v3) + 3).toNat (by omega) ((7 * x.v0 + 3 * x.v1 - 7 * x.v2 - 3 * x.v3) + 1).toNat (by omega)
    ((-4 * x.v0 + 3 * x.v1 - 2 * x.v2 + 4 * x.v3) + 1).toNat (by omega) ((-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3) + 0).toNat (by omega)
  simp only [Int.toNat_of_nonneg (show (0 : Int) ≤ (-10 * x.v0 + 6 * x.v1 - 3 * x.v2 + 9 * x.v3) + 3 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (7 * x.v0 + 3 * x.v1 - 7 * x.v2 - 3 * x.v3) + 1 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-4 * x.v0 + 3 * x.v1 - 2 * x.v2 + 4 * x.v3) + 1 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-2 * x.v0 - x.v1 + 2 * x.v2 + x.v3) + 0 by omega), Int.add_sub_cancel] at this
  exact this (hx ▸ h)

/-- `γ' = ⟨-535, -461, -535, -461⟩`, the Galois conjugate of `gam 7` in `ℚ(√181)`. -/
def gp7 : OM := ⟨-535, -461, -535, -461⟩

theorem sos7 (x : OM) : 1958 * tr (gp7 * (x * conj x)) =
    11 * ((-1650 * x.v0 + 1427 * x.v1 - 1650 * x.v2 + 1427 * x.v3) * (-1650 * x.v0 + 1427 * x.v1 - 1650 * x.v2 + 1427 * x.v3)) + 428065 * ((7 * x.v0 - 6 * x.v1 + 7 * x.v2 - 6 * x.v3) * (7 * x.v0 - 6 * x.v1 + 7 * x.v2 - 6 * x.v3)) + 16109 * ((-40 * x.v0 + 91 * x.v1 + 40 * x.v2 - 91 * x.v3) * (-40 * x.v0 + 91 * x.v1 + 40 * x.v2 - 91 * x.v3)) + 3463435 * ((-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) * (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3)) := by
  simp only [gp7, conj, tr, mul_def]; grind

def box7 (y0 y1 y2 y3 : Int) : OM := ⟨6 * y0 + 19 * y1 + 4 * y2 + 5 * y3, 7 * y0 + 22 * y1 + 4 * y2 + 9 * y3, 6 * y0 + 19 * y1 + 2 * y2 + 14 * y3, 7 * y0 + 22 * y1 + 3 * y2 + 13 * y3⟩

theorem box7_ok : ∀ i0 : Nat, i0 < 5 → ∀ i1 : Nat, i1 < 1 → ∀ i2 : Nat, i2 < 1 →
    ∀ i3 : Nat, i3 < 1 →
    box7 ((i0 : Int) - 2) ((i1 : Int) - 0) ((i2 : Int) - 0) ((i3 : Int) - 0) *
      conj (box7 ((i0 : Int) - 2) ((i1 : Int) - 0) ((i2 : Int) - 0) ((i3 : Int) - 0)) ≠ gam 7 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem noSol7 (x : OM) (h : x * conj x = gam 7) : False := by
  have hQ : tr (gp7 * (x * conj x)) = 860 := by rw [h]; decide
  have hS := sos7 x
  rw [hQ] at hS

  have s0 := sq_nonneg' (-1650 * x.v0 + 1427 * x.v1 - 1650 * x.v2 + 1427 * x.v3)
  have s1 := sq_nonneg' (7 * x.v0 - 6 * x.v1 + 7 * x.v2 - 6 * x.v3)
  have s2 := sq_nonneg' (-40 * x.v0 + 91 * x.v1 + 40 * x.v2 - 91 * x.v3)
  have s3 := sq_nonneg' (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3)
  have b0 := le_of_sq_lt (-1650 * x.v0 + 1427 * x.v1 - 1650 * x.v2 + 1427 * x.v3) 391 (by decide) (by omega)
  have b1 := le_of_sq_lt (7 * x.v0 - 6 * x.v1 + 7 * x.v2 - 6 * x.v3) 1 (by decide) (by omega)
  have b2 := le_of_sq_lt (-40 * x.v0 + 91 * x.v1 + 40 * x.v2 - 91 * x.v3) 10 (by decide) (by omega)
  have b3 := le_of_sq_lt (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) 0 (by decide) (by omega)
  have hx : x = box7 (-9 * x.v0 + 5 * x.v1 - 13 * x.v2 + 14 * x.v3) (4 * x.v0 - 4 * x.v1 + 3 * x.v2 - 2 * x.v3) (-4 * x.v0 + 9 * x.v1 + 4 * x.v2 - 9 * x.v3) (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) := by
    ext <;> simp only [box7] <;> omega
  have := box7_ok ((-9 * x.v0 + 5 * x.v1 - 13 * x.v2 + 14 * x.v3) + 2).toNat (by omega) ((4 * x.v0 - 4 * x.v1 + 3 * x.v2 - 2 * x.v3) + 0).toNat (by omega)
    ((-4 * x.v0 + 9 * x.v1 + 4 * x.v2 - 9 * x.v3) + 0).toNat (by omega) ((-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) + 0).toNat (by omega)
  simp only [Int.toNat_of_nonneg (show (0 : Int) ≤ (-9 * x.v0 + 5 * x.v1 - 13 * x.v2 + 14 * x.v3) + 2 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (4 * x.v0 - 4 * x.v1 + 3 * x.v2 - 2 * x.v3) + 0 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-4 * x.v0 + 9 * x.v1 + 4 * x.v2 - 9 * x.v3) + 0 by omega),
    Int.toNat_of_nonneg (show (0 : Int) ≤ (-x.v0 + 2 * x.v1 + x.v2 - 2 * x.v3) + 0 by omega), Int.add_sub_cancel] at this
  exact this (hx ▸ h)

theorem noSol (i : Nat) (hi : i < 8) (x : OM) (h : x * conj x = gam i) : False := by
  match i, hi with
  | 0, _ => exact noSol0 x h
  | 1, _ => exact noSol1 x h
  | 2, _ => exact noSol2 x h
  | 3, _ => exact noSol3 x h
  | 4, _ => exact noSol4 x h
  | 5, _ => exact noSol5 x h
  | 6, _ => exact noSol6 x h
  | 7, _ => exact noSol7 x h

end V3439

end CyclicHadamard
