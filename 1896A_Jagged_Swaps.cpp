#include <iostream>
#include <vector>
using namespace std;

int main() {

    int n;
    cin >> n;

    for(int i = 0; i < n; i++) {

        int sz;
        cin >> sz;

        vector<int> nums(sz);
        for(int j = 0; j < sz; j++)
            cin >> nums[j];
        
        if(nums[0] == 1) cout << "YES";
        else cout << "NO";

        cout << endl;

    }

    return 0;
}