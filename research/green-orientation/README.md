# Orientação dos pares Green por menores de Hurwitz

Extensão do GoN #360 (d735f3f). A pergunta é se a transformação normalizada por diferença dividida admite um domínio invariante que preserve o sinal das próximas âncoras. Aqui obtemos um domínio exato em termos dos dois perfis e um teste de sensibilidade ao último coeficiente. Continuamos sem uma prova da pertinência da C3 a esse domínio em todas as ordens.

## Convenção e transporte

Na variável x = −z, escreva P_j(x) = U_j(−x) e w_j = W_j(0). Se a,b,c são as sequências de coeficientes de P_j,P_{j+1},P_{j+2}, todas com termo constante 1, então

    a[t+1] − b[t+1] = k c[t],   k = κ_{j+1} = a[1] − b[1].

O sinal é o oposto do das inclinações na variável z. A convenção da matriz de Hurwitz aqui é a de coeficientes ascendentes. As linhas, em pares, são b e a, seguidas de b e a deslocadas uma casa à direita, depois duas casas e assim por diante. Denote por Δ_N(a,b) o determinante do quadrado principal inicial de ordem N. Δ₀=Δ₁=1.

Subtraia a primeira linha de cada par da segunda. A matriz de eliminação tem determinante um. Após expandir pela primeira coluna, cada linha de índice par (começando em zero) do quadrado restante traz o fator k. Assim

    Δ_N(a,b) = k^⌊N/2⌋ Δ_{N−1}(b,c),  N≥1.

Orientation.lean formaliza o fator como um produto de pesos alternados k,1. O lema two_weights acrescenta um fator k a cada duas linhas. Para N=2, Δ₂=a[1]−b[1]. Logo a condição de todos os Δ_N estritamente positivos garante k>0, permite construir c e se preserva na nova dupla. O teorema invariant dá também a implicação inversa. Trata-se de uma caracterização da orientação, sem redução automática a um número fixo de desigualdades.

## Massa terminal sem normalização pela incógnita

Na cadeia regular até o penúltimo perfil, mass_test prova por indução, para N≥2,

    Δ_N(P_j,P_{j+1}) w_{j+1} = Δ_{N−2}(P_j,P_{j+1}) w_{j+N}.

A demonstração termina com a inclinação da última dupla. Só exige perfis normalizados até j+N−1. O último w pode ser zero. Para j=0 e Δ_{N−2} não nulo, a leitura Δ_N/Δ_{N−2} é w_N/w₁, ou d_{N−1}/h₀ na normalização do #360. O sinal seguinte pode ser testado antes de formar o novo perfil. O cálculo por determinantes serve de conferência e de análise de sensibilidade, sem substituir a implementação compacta do #360.

## Defeito terminal

Mantendo o restante fixo, uma variação δ na entrada superior direita muda o determinante por

    Δ_N(novo) − Δ_N(antigo) = (−1)^(N−1) δ Δ_{N−2}.

Os lemas cofactor e terminal demonstram a fórmula. No par inicial, a transformação da fonte dá b[j]=(j+1)a[j+1]/a[1]. Para N≥2, alterar a[N] de forma relativa muda b[N−1] na mesma proporção. Só essa entrada é visível na matriz de ordem N e os menores anteriores ficam intactos. Havendo orientação positiva até N e b[N−1]>0, a distância relativa até o sinal zero nessa direção de perturbação é

    ε_N = Δ_N / (Δ_{N−2} b[N−1]).

Uma direção coordenada não descreve a incerteza simultânea dos jets da C3. Em particular o teste não desconta nem substitui correlações materiais.

## Experimento

probe.py usa os coeficientes da fonte C3/48 do #360, pela soma cabeça e cauda, Arb 8500 bits, grau 128 e ordem Gamma 1300. Calcula os 64 menores por eliminação intervalar sem pivoteamento, antes de consultar transport. Confere as 63 razões (ordens 2 a 64) com as massas. Os cortes 1200 e 512 repartem a mesma cauda profunda. São conferências de consistência intervalar. As estimativas da fonte são herdadas dos PRs anteriores.

| N | ε_N aproximado |
|---|---:|
| 2 | 0,074844 |
| 3 | 0,016796 |
| 4 | 0,003233 |
| 64 | 9,87645 × 10⁻³⁰ |

No teste sintético, multiplicamos a[64] e b[63] por 1+10⁻²⁸. Os coeficientes disponíveis continuam positivos e estritamente log-côncavos em cada perfil. Nos índices compartilhados, b[j]/a[j] decresce estritamente a partir de 1. Os menores de ordem até 63 permanecem positivos. A razão Δ₆₄/Δ₆₂ passa de aproximadamente 1,881 × 10⁻²⁴¹ para −1,716 × 10⁻²⁴⁰. Assim essas condições locais sobre os jets finitos não bastam para garantir a orientação seguinte. Nenhuma fonte aritmética perturbada é postulada. O exemplo não contradiz a positividade da C3.

## Reprodução

Com Lean 4.32.0, Mathlib do CSA e python-flint 0.8.0, executar nesta pasta

    bash check.sh CAMINHO_CSA

O script audita os teoremas Lean e compara margins.csv e result.log. As linhas de margins.csv registram Δ_N, Δ_N/Δ_{N−2}, ε_N e κ_{N−1}. Os dados numéricos e a realização analítica da fonte permanecem separados das identidades abstratas em Lean.
