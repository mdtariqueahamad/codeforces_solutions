#include <iostream>
using namespace std;

int main() {

    int n;
    cin >> n;

    for(int i = 0; i < n; i++) {

        int num;
        cin >> num;

        num % 3 == 0? cout << "Second": cout << "First";
        cout << endl;
    }

    return 0;
}