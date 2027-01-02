# C3/48 — referência congelada, retorno e homotopia terminal

Extensão do #353. A proposta da coluna não pode consultar o retorno que
pretendemos medir. Esta investigação não prova positividade em ordem
arbitrária nem apresenta uma nova derivação analítica C3 em Lean.

## Fonte e procedimento

Utilizamos a mesma fonte material C3/48, seed, células, correção de
bordo e fator completante do rebuild.py anterior. A única mudança nesse
arquivo é proteger a execução principal para permitir importação.
Arb 2200 bits, 24 direções por setor, cortes 128,256,512,1200, ordens Gamma
240,400,700,1000. A fonte histórica de 208 momentos a 8500 bits, verificável
pelo hash do #353, é usada **somente** como conferência e âncora terminal,
nunca na proposta das direções.

Para cada corte M, escrevemos H=completion*head_M e T=completion*tail_M.
Construímos todos os polinômios pelos pontos médios dos momentos de H,
via recorrência de três termos assinada. Normalizamos por sqrt(|pivô|);
pivôs negativos são permitidos *na proposta*, sem supor positividade.
Congelamos as quatro propostas antes de calcular a cauda. Testamos
a malha diádica de trabalho e arredondamentos absolutos de 35 e 50 casas.
A diagonal triangular da transformação é não nula.

Para F_lambda=H+lambda T, Q_lambda=-F'_lambda/(2F_lambda), extraímos
h_k=(-1)^(k+1) [z^(2k+1)] Q_lambda. Para lambda diferente de 1 a função
pode não ser par; o experimento usa apenas esses jatos da leitura
logarítmica, não afirma que sejam momentos canônicos de alturas.

A avaliação de Q usa os quatro termos do numerador F'F e os quatro
termos de F², então a divisão e somente então os jatos e pareamentos.
Há duas identidades de diferença exatas:

    Q_lambda-Q_0 = -lambda (H T' - H' T)/(2 H (H+lambda T))
    Q_lambda-Q_1 = -(lambda-1)(H T' - H' T)/(2 (H+T)(H+lambda T)).

A diferença é contraída antes da leitura de máximos. Conferimos
sobreposição de todos os jatos e de todos os pareamentos entre a rota
direta e a rota da diferença. Estes quatro produtos são a polarização
algébrica da leitura logarítmica; não afirmamos uma identificação termo
a termo com os canais Bézout nativos HH/HT/TH/TT da TFVD.

## A independência de cutoff melhora a informação da cauda

No corte 128, o resto Gamma direto é largo demais para certificar a
ordem 24. Sem trocar a cabeça nem qualquer coluna congelada, usamos

    T_M = H_1200 - H_M + T_1200.

Os jatos de cauda reendereçados sobrepõem os da cauda direta em todos
os cortes testados. A igualdade vem da identidade de síntese completa
da mesma família, não de uma escolha da fonte que melhor funciona.
A fonte final diretamente reconstruída e a fonte histórica conferem.
Em particular, 24/24 pivôs H e K são positivos em cada corte e cada
variante (576 verificações de pivôs, não 576 direções distintas).
No corte 128, a rota do resto direto certificou apenas 16 H e 15 K;
o reendereçamento certificou 24 H e 24 K.

| Corte | Prefixo positivo cabeça H/K | Prefixo completo H/K |
|--:|--:|--:|
| 128 | 12/12 | 24/24 |
| 256 | 13/14 | 24/24 |
| 512 | 14/15 | 24/24 |
| 1200 | 16/16 | 24/24 |

A primeira direção fora do prefixo tem diagonal estritamente negativa
na referência congelada. Portanto, a cabeça não é simplesmente uma
aproximação inconclusiva da forma positiva.

## Separação do erro de construção e defeito do retorno

No corte 1200, máximos dos módulos dos cruzamentos, calculados somente
após o readout em cada par de direções:

| Setor | Casas | Cabeça G0 | Retorno D1 = G1−G0 |
|---|---:|---:|---:|
| H | 35 | 7,51642e-37 | 0,286753743594 |
| H | 50 | 7,30287e-52 | 0,286753743594 |
| K | 35 | 2,74933e-38 | 1,23460318840 |
| K | 50 | 2,90834e-53 | 1,23460318840 |

A intervenção na precisão reduz o resíduo de construção em ~15 ordens,
sem mudar o defeito material aos algarismos apresentados. O defeito
continua relativo à referência e ao cutoff; não é um invariante
intrínseco nem uma cota do custo das reservas #352/#353.

No corte 1200, a 17ª diagonal da cabeça é -1 nos dois setores. A
contribuição do retorno é +1,00311555303 (H), +2,14445620252 (K).
A razão do pivô completo pela diagonal é 0,573728107247 H,
1,06108941573e-5 K. Na direção 24 é 4,78042291956e-29 H e
5,96264398903e-31 K. A pequena razão mede a redundância desta
referência congelada, e não uma perda de positividade da fonte.

## Homotopia terminal

Amostramos lambda=0,0.5,0.9,0.99,0.999,1 e, na variante 50 casas,
lambda=1-10^-k, k=4,8,...,64. Também verificamos intervalos CONTÍNUOS
[1-10^-k,1] para k=4,8,...,80, ancorando a diferença em Q_1.
Na segunda rota intervalar mantemos o fator lambda-1 compartilhado
até a contração bilinear, depois formamos G1 + (lambda-1)K.
As duas rotas passaram nos mesmos primeiros k da malha.

| Corte | Primeiro ponto amostrado 24/24 H/K (k) | Primeiro intervalo certificado 24/24 H/K (k) |
|--:|--:|--:|
| 128 | 56/60 | 64/68 |
| 256 | 48/52 | 56/60 |
| 512 | 36/36 | 48/52 |
| 1200 | 28/32 | 40/44 |

Essas são larguras suficientes **na malha testada**, não fronteiras
ótimas, e não inferimos monotonicidade em lambda, nem uma lei
assintótica entre ordem e cutoff. O teste de intervalo que não passa
pode ser inconclusivo; a coluna first_failed_pivot dos testes pontuais
registra a distinção. Todos os intervalos incluem o endpoint.

## Formalização (Frozen.lean)

Sete teoremas: quatro produtos, identidade de diferença do log-derivado,
âncora terminal, resíduo congelado, perda quadrática de Schur, sua
não-negatividade sob positividade, e reendereçamento da cauda.
Se A0 x0=b0 e A1=A0+DeltaA, b1=b0+Deltab então
r=b1-A1 x0=Deltab-DeltaA x0. Se A1 x*=b1, a diferença entre
energia congelada e energia de Schur é exatamente
(x0-x*)^T A1 (x0-x*). É uma identidade antes de qualquer estimativa.
Não requer positividade da cabeça e não prova positividade de A1.
A homotopia dos coeficientes é não linear: não identificar DeltaA
com lambda vezes uma matriz de cauda.

## Reprodução

Python 3.12, python-flint 0.8.0. Em checkout GoN, com arquivo moments.txt
do #353, execute:

    bash research/c3-frozen-reference/check.sh /path/to/moments.txt

Sem argumento, o script reconstrói o arquivo pelo rebuild.py histórico.
Com ambiente Mathlib do CSA (Lean 4.32.0):

    cd CSA
    lake env lean -DwarningAsError=true ABS_PATH/Frozen.lean

Os sete relatórios de axiomas constam em axioms.txt. Os CSVs registram
intervalos com impressão arredondada posterior aos testes. Não se
afirma uma prova Lean dos dados Arb, dos restos Gamma ou da positividade
em todas as ordens. A fonte material histórica e suas estimativas
analíticas são as hipóteses herdadas de #353.
